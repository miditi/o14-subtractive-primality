#!/usr/bin/env bash
# 门禁自测：故意造错，看四道门抓不抓得住。
# 要点：审计.py 用 `lake env lean` 探针（import O14），所以每个案子必须
#       整包复制 + `lake build` 重建 olean，否则探针用的是旧 olean（假通过）。
# 用法：bash 门禁自测.sh
set -u
ROOT=$(cd "$(dirname "$0")" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
PASS=0; FAIL=0

fresh () {
  cd "$ROOT"
  rm -rf "$ROOT/.自测临时"; mkdir -p "$ROOT/.自测临时"
  rsync -a --exclude '.自测临时*' --exclude '.git' "$ROOT"/ "$ROOT/.自测临时"/
  cd "$ROOT/.自测临时"
}
ins () { # 在 namespace O14 内（`end O14` 之前）插一段
python3 - "$1" <<'PY'
import io,sys
p='O14.lean'; s=io.open(p,encoding='utf-8').read()
i=s.rstrip().rfind('end O14')
s=s[:i]+sys.argv[1]+'\n\n'+s[i:]
io.open(p,'w',encoding='utf-8').write(s)
PY
}
verdict () { # name expected actual
  if [ "$2" = "$3" ]; then echo "✔ 抓到   $1  → exit $3（期望 $2）"; PASS=$((PASS+1))
  else echo "✘ 没抓到 $1  → exit $3（期望 $2）"; FAIL=$((FAIL+1)); fi
}

echo "== A. 注入 sorry"
fresh; ins 'theorem inject_sorry : (1 : Nat) = 2 := by sorry'
lake build >/dev/null 2>&1
python3 审计.py >A.log 2>&1; e=$?; grep -qi sorryAx A.log && echo "   证据：审计报 sorryAx" || echo "   ⚠ 未见 sorryAx 字样"; verdict "A sorry 注入" 1 $e

echo "== B. 注入自定义公理并在定理里用它"
fresh; ins 'axiom inject_fake : (0 : Nat) = 1
theorem inject_uses : (0 : Nat) = 1 := inject_fake'
lake build >/dev/null 2>&1
python3 审计.py >B.log 2>&1; e=$?; grep -m1 inject_uses B.log | sed 's/^/   /'; verdict "B 白名单外公理" 1 $e

echo "== C. 把词表引用的定理改名"
fresh
python3 - <<'PY'
import io
p='O14.lean'; s=io.open(p,encoding='utf-8').read()
s=s.replace('theorem k_open_is_rfl','theorem k_open_is_rfl_renamed',1)
io.open(p,'w',encoding='utf-8').write(s)
PY
lake build >/dev/null 2>&1
python3 词表核对.py >C.log 2>&1; e=$?; grep -m1 -i "不存在" C.log | sed 's/^/   /'; verdict "C 定理被改名" 1 $e

echo "== D. 篡改词表登记的公理集（只改表，不重建）"
fresh
python3 - <<'PY'
import io
p='词表.tsv'; L=io.open(p,encoding='utf-8').read().split('\n')
for i,l in enumerate(L):
    if 'k_open_is_rfl' in l:
        c=l.split('\t'); c[3]='propext'; L[i]='\t'.join(c); break
io.open(p,'w',encoding='utf-8').write('\n'.join(L))
PY
python3 词表核对.py >D.log 2>&1; e=$?; grep -m1 -i "k_open_is_rfl" D.log | sed 's/^/   /'; verdict "D 词表公理集被改" 1 $e

echo "== E. 注入语法错误"
fresh; ins 'theorem inject_bad : = 1'
lake build >E.log 2>&1; e=$?; grep -m1 -i "error" E.log | sed 's/^/   /'; verdict "E 语法错" 1 $e

echo "== F. 白名单登记得比实测宽（多登公理）"
fresh
printf 'pairs_ge_one_at_97\ttheorem\tpropext,Classical.choice,Quot.sound\n' >> 公理白名单.tsv
python3 审计.py >F.log 2>&1; e=$?; grep -m1 -i "pairs_ge_one_at_97" F.log | sed 's/^/   /'; verdict "F 白名单过宽" 1 $e

cd "$ROOT"
echo; echo "通过 $PASS 项，未按预期 $FAIL 项"
