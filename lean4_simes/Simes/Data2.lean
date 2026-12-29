import Simes.Dual

namespace Simes.K2

open Tree Rule

def t0 : Tree 2 := leaf 0 (1/1)
def t1 : Tree 2 := leaf 1 (1/2)
def t2 : Tree 2 := branch (1/2) t0 t1

def tree := t2

def r0 : Rule 2 := row
  (fun _ => none)
  (fun _ => paid)
def r1 : Rule 2 := row
  (fun i => if i.val = 0 then some (1/2) else none)
  (fun i => if i.val = 0 then r0 else paid)

def rule := r1
def g : Q := 3/4

end Simes.K2
