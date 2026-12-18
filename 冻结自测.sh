#!/usr/bin/env bash
# 冻结自测.sh —— 冻结链的负样本自测。
#
# 一条"永远 exit 0"的门毫无价值。这里造六个案子，其中五个必须红。
# 在临时副本里做，不动正在用的包。
#
# 用法：bash 冻结自测.sh > 冻结自测.out 2>&1; echo $?

set -u
SRC=$(cd "$(dirname "$0")" && pwd)
WK=${TMPDIR:-/tmp}/冻结自测.$$
rm -rf "$WK"; mkdir -p "$WK"

# 只搬冻结面上的文件
python3 - "$SRC" "$WK" <<'PY'
import os, shutil, sys
src, dst = sys.argv[1], sys.argv[2]
sys.path.insert(0, src)
import importlib.util
spec = importlib.util.spec_from_file_location("fz", os.path.join(src, "冻结.py"))
fz = importlib.util.module_from_spec(spec); spec.loader.exec_module(fz)
for rel in fz.FILES + ["冻结.json"]:
    s, d = os.path.join(src, rel), os.path.join(dst, rel)
    os.makedirs(os.path.dirname(d), exist_ok=True)
    shutil.copy2(s, d)
print("搬入", len(fz.FILES) + 1, "个文件")
PY

cd "$WK" || exit 9
PASSED=0; TOTAL=0
chk() {  # chk 名字 期望码 实际码
    TOTAL=$((TOTAL+1))
    if [ "$2" = "$3" ]; then PASSED=$((PASSED+1)); printf 'PASS  %-34s 期望 %s 实得 %s\n' "$1" "$2" "$3"
    else printf 'FAIL  %-34s 期望 %s 实得 %s\n' "$1" "$2" "$3"; fi
}

echo "=== 案 0：干净状态必须绿 ==="
python3 冻结.py >/dev/null 2>&1; chk "干净状态" 0 $?

echo "=== 案 1：改源码一个字节，必须红并指名 O14.lean ==="
cp O14.lean O14.bak
python3 - <<'PY'
p='O14.lean'; b=open(p,'rb').read(); open(p,'wb').write(b.replace(b'\n',b'\n ',1))
PY
OUT=$(python3 冻结.py 2>&1); RC=$?
chk "改 O14.lean" 1 $RC
echo "$OUT" | grep -q "O14.lean：已变、未进链" && { PASSED=$((PASSED+1)); echo "PASS  指名到文件"; } || echo "FAIL  没指名到文件"
TOTAL=$((TOTAL+1))
cp O14.bak O14.lean

echo "=== 案 2：只改表不改链，必须红并指名表述 ==="
cp 依赖图.tsv 依赖图.bak
printf 'x\t1\tfake\n' >> 依赖图.tsv
OUT=$(python3 冻结.py 2>&1); RC=$?
chk "改依赖图.tsv" 1 $RC
echo "$OUT" | grep -q "依赖图.tsv：已变、未进链" && { PASSED=$((PASSED+1)); echo "PASS  指名到表"; } || echo "FAIL  没指名到表"
TOTAL=$((TOTAL+1))
cp 依赖图.bak 依赖图.tsv
python3 冻结.py >/dev/null 2>&1; chk "恢复后回绿" 0 $?

echo "=== 案 3：改末节理由，必须红（账不能回填） ==="
cp 冻结.json 冻结.bak
python3 - <<'PY'
import io,json
c=json.load(io.open('冻结.json',encoding='utf-8'))
c['链'][-1]['理由']='偷偷改一下理由'
io.open('冻结.json','w',encoding='utf-8',newline='\n').write(json.dumps(c,ensure_ascii=False,indent=1,sort_keys=True))
PY
OUT=$(python3 冻结.py 2>&1); RC=$?
chk "改末节理由" 1 $RC
echo "$OUT" | grep -q "被改过" && { PASSED=$((PASSED+1)); echo "PASS  报'被改过'"; } || echo "FAIL  没报被改过"
TOTAL=$((TOTAL+1))
cp 冻结.bak 冻结.json

echo "=== 案 4：删中间节点，必须红（链条不能抽页） ==="
# 冻结链只在文件真变了才写节点，所以每次先动一个字节再造节点
printf '\n# 自测用注释一\n' >> 规模.py
python3 冻结.py --update "第 2 节：规模.py 追加一行注释，用来造中间节点测抽页" >/dev/null 2>&1
printf '\n# 自测用注释二\n' >> 规模.py
python3 冻结.py --update "第 3 节：规模.py 再追加一行，让链条有三节可抽" >/dev/null 2>&1
python3 冻结.py >/dev/null 2>&1; chk "三节状态" 0 $?
cp 冻结.json 冻结3.bak
python3 - <<'PY'
import io,json
c=json.load(io.open('冻结.json',encoding='utf-8'))
del c['链'][1]
for i,n in enumerate(c['链'],1): n['序号']=i
io.open('冻结.json','w',encoding='utf-8',newline='\n').write(json.dumps(c,ensure_ascii=False,indent=1,sort_keys=True))
PY
python3 冻结.py >/dev/null 2>&1; chk "抽掉中间一节" 1 $?
cp 冻结3.bak 冻结.json

echo "=== 案 5：空理由 / 敷衍理由追加，必须拒 ==="
python3 冻结.py --update "短" >/dev/null 2>&1; chk "理由过短" 1 $?
python3 冻结.py --update "更新" >/dev/null 2>&1; chk "理由是'更新'" 1 $?

echo "=== 案 6：无变化时追加，不许写空节点 ==="
BEFORE=$(python3 -c "import json,io;print(len(json.load(io.open('冻结.json',encoding='utf-8'))['链']))")
python3 冻结.py --update "第 4 节：这一节根本没有文件变化，应当被拒" >/dev/null 2>&1; RC=$?
AFTER=$(python3 -c "import json,io;print(len(json.load(io.open('冻结.json',encoding='utf-8'))['链']))")
chk "无变化不写节点" 0 $RC
TOTAL=$((TOTAL+1))
[ "$BEFORE" = "$AFTER" ] && { PASSED=$((PASSED+1)); echo "PASS  节数没变（$BEFORE）"; } || echo "FAIL  多写了一节（$BEFORE→$AFTER）"

echo
echo "=== 锚点 ==="
python3 冻结.py --锚

echo
echo "通过 $PASSED / $TOTAL"
cd /; rm -rf "$WK"
[ "$PASSED" = "$TOTAL" ] && exit 0 || exit 1
