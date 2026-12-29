import Simes.Dual

namespace Simes.K5

open Tree Rule

def t0 : Tree 5 := leaf 0 (1/1)
def t1 : Tree 5 := leaf 1 (1/2)
def t2 : Tree 5 := leaf 2 (1/3)
def t3 : Tree 5 := leaf 3 (1/4)
def t4 : Tree 5 := leaf 4 (1/5)
def t5 : Tree 5 := branch (4/5) t3 t4
def t6 : Tree 5 := branch (3/4) t2 t5
def t7 : Tree 5 := leaf 3 (1/3)
def t8 : Tree 5 := branch (3/4) t7 t4
def t9 : Tree 5 := branch (4/5) t8 t4
def t10 : Tree 5 := branch (4/5) t6 t9
def t11 : Tree 5 := branch (2/3) t1 t10
def t12 : Tree 5 := leaf 2 (1/2)
def t13 : Tree 5 := branch (2/3) t12 t5
def t14 : Tree 5 := branch (3/4) t13 t5
def t15 : Tree 5 := leaf 3 (1/2)
def t16 : Tree 5 := branch (2/3) t15 t4
def t17 : Tree 5 := branch (3/4) t16 t4
def t18 : Tree 5 := branch (4/5) t17 t4
def t19 : Tree 5 := branch (4/5) t14 t18
def t20 : Tree 5 := branch (3/4) t11 t19
def t21 : Tree 5 := leaf 1 (1/3)
def t22 : Tree 5 := branch (3/4) t21 t5
def t23 : Tree 5 := branch (2/3) t12 t22
def t24 : Tree 5 := branch (3/5) t23 t18
def t25 : Tree 5 := branch (3/4) t20 t24
def t26 : Tree 5 := branch (1/2) t0 t25
def t27 : Tree 5 := leaf 1 (1/1)
def t28 : Tree 5 := leaf 0 (1/2)
def t29 : Tree 5 := branch (1/2) t27 t28
def t30 : Tree 5 := branch (2/3) t29 t10
def t31 : Tree 5 := leaf 2 (1/1)
def t32 : Tree 5 := branch (1/3) t31 t21
def t33 : Tree 5 := branch (3/4) t32 t5
def t34 : Tree 5 := leaf 3 (1/1)
def t35 : Tree 5 := leaf 2 (1/4)
def t36 : Tree 5 := branch (1/4) t34 t35
def t37 : Tree 5 := branch (4/5) t36 t4
def t38 : Tree 5 := branch (1/2) t33 t37
def t39 : Tree 5 := branch (2/3) t30 t38
def t40 : Tree 5 := branch (1/3) t31 t22
def t41 : Tree 5 := branch (1/3) t27 t2
def t42 : Tree 5 := branch (3/4) t41 t5
def t43 : Tree 5 := branch (1/2) t40 t42
def t44 : Tree 5 := branch (1/3) t34 t2
def t45 : Tree 5 := branch (3/5) t44 t4
def t46 : Tree 5 := branch (4/7) t43 t45
def t47 : Tree 5 := branch (34/55) t39 t46
def t48 : Tree 5 := branch (262/427) t26 t47
def t49 : Tree 5 := branch (2/3) t28 t10
def t50 : Tree 5 := branch (1/2) t27 t49
def t51 : Tree 5 := leaf 0 (1/3)
def t52 : Tree 5 := branch (1/3) t31 t51
def t53 : Tree 5 := branch (3/4) t52 t5
def t54 : Tree 5 := branch (1/2) t53 t37
def t55 : Tree 5 := branch (2/3) t50 t54
def t56 : Tree 5 := branch (1/2) t31 t5
def t57 : Tree 5 := branch (2/3) t56 t5
def t58 : Tree 5 := branch (3/4) t57 t5
def t59 : Tree 5 := branch (1/2) t58 t37
def t60 : Tree 5 := branch (3/4) t55 t59
def t61 : Tree 5 := branch (2/3) t1 t51
def t62 : Tree 5 := branch (3/4) t61 t5
def t63 : Tree 5 := branch (1/2) t31 t62
def t64 : Tree 5 := leaf 1 (1/4)
def t65 : Tree 5 := branch (1/4) t34 t64
def t66 : Tree 5 := branch (4/5) t65 t4
def t67 : Tree 5 := branch (1/2) t63 t66
def t68 : Tree 5 := branch (1/2) t34 t4
def t69 : Tree 5 := branch (2/3) t68 t4
def t70 : Tree 5 := branch (3/4) t69 t4
def t71 : Tree 5 := branch (4/5) t70 t4
def t72 : Tree 5 := branch (4/5) t67 t71
def t73 : Tree 5 := branch (9/14) t60 t72
def t74 : Tree 5 := branch (17/25) t48 t73
def t75 : Tree 5 := branch (1/2) t0 t1
def t76 : Tree 5 := branch (2/3) t75 t10
def t77 : Tree 5 := branch (2/3) t76 t54
def t78 : Tree 5 := branch (4/7) t50 t77
def t79 : Tree 5 := branch (1/2) t75 t30
def t80 : Tree 5 := branch (3/4) t79 t59
def t81 : Tree 5 := branch (3/11) t78 t80
def t82 : Tree 5 := branch (3/4) t51 t5
def t83 : Tree 5 := branch (2/3) t1 t82
def t84 : Tree 5 := branch (1/2) t31 t83
def t85 : Tree 5 := branch (1/2) t84 t71
def t86 : Tree 5 := branch (4/5) t85 t71
def t87 : Tree 5 := branch (8/11) t81 t86
def t88 : Tree 5 := branch (391/1238) t74 t87

def tree := t88

def r0 : Rule 5 := row
  (fun _ => none)
  (fun _ => paid)
def r1 : Rule 5 := row
  (fun i => if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r2 : Rule 5 := row
  (fun i => if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r3 : Rule 5 := row
  (fun i => if i.val = 2 then some (4/25) else if i.val = 3 then some (2/5) else none)
  (fun i => if i.val = 2 then r1 else if i.val = 3 then r2 else paid)
def r4 : Rule 5 := row
  (fun i => if i.val = 2 then some (3/25) else none)
  (fun i => if i.val = 2 then r3 else paid)
def r5 : Rule 5 := row
  (fun i => if i.val = 2 then some (6/25) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r6 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 2 then r1 else if i.val = 3 then r5 else paid)
def r7 : Rule 5 := row
  (fun i => if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 3 then r2 else paid)
def r8 : Rule 5 := row
  (fun i => if i.val = 1 then some (51/125) else if i.val = 2 then some (8/25) else if i.val = 3 then some (3/5) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r6 else if i.val = 3 then r7 else paid)
def r9 : Rule 5 := row
  (fun i => if i.val = 1 then some (21/125) else if i.val = 2 then some (1/5) else none)
  (fun i => if i.val = 1 then r4 else if i.val = 2 then r8 else paid)
def r10 : Rule 5 := row
  (fun i => if i.val = 2 then some (27/100) else if i.val = 3 then some (77/80) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r2 else paid)
def r11 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r12 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (109/200) else if i.val = 3 then some (59/60) else none)
  (fun i => if i.val = 1 then r10 else if i.val = 2 then r11 else if i.val = 3 then r7 else paid)
def r13 : Rule 5 := row
  (fun i => if i.val = 3 then some (9/10) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r14 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 3 then some (9/10) else none)
  (fun i => if i.val = 1 then r13 else if i.val = 3 then r0 else paid)
def r15 : Rule 5 := row
  (fun i => if i.val = 1 then some (3/20) else if i.val = 3 then some (67/160) else none)
  (fun i => if i.val = 1 then r1 else if i.val = 3 then r2 else paid)
def r16 : Rule 5 := row
  (fun i => if i.val = 1 then some (23/50) else if i.val = 2 then some (51/400) else if i.val = 3 then some (3/5) else none)
  (fun i => if i.val = 1 then r14 else if i.val = 2 then r15 else if i.val = 3 then r7 else paid)
def r17 : Rule 5 := row
  (fun i => if i.val = 2 then some (33/100) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r18 : Rule 5 := row
  (fun i => if i.val = 2 then some (113/200) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r17 else paid)
def r19 : Rule 5 := row
  (fun i => if i.val = 2 then some (113/200) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r18 else paid)
def r20 : Rule 5 := row
  (fun i => if i.val = 1 then some (23/50) else if i.val = 2 then some (0/1) else if i.val = 3 then some (3/5) else none)
  (fun i => if i.val = 1 then r12 else if i.val = 2 then r16 else if i.val = 3 then r19 else paid)
def r21 : Rule 5 := row
  (fun i => if i.val = 1 then some (47/500) else if i.val = 2 then some (127/400) else none)
  (fun i => if i.val = 1 then r9 else if i.val = 2 then r20 else paid)
def r22 : Rule 5 := row
  (fun i => if i.val = 1 then some (13/100) else none)
  (fun i => if i.val = 1 then r21 else paid)
def r23 : Rule 5 := row
  (fun i => if i.val = 2 then some (7391/12200) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r24 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r25 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (7547/9150) else none)
  (fun i => if i.val = 1 then r23 else if i.val = 2 then r24 else paid)
def r26 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r27 : Rule 5 := row
  (fun i => if i.val = 1 then some (849/1220) else if i.val = 3 then some (9649/9760) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 3 then r2 else paid)
def r28 : Rule 5 := row
  (fun i => if i.val = 1 then some (4581/6100) else if i.val = 2 then some (0/1) else if i.val = 3 then some (7283/7320) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r27 else if i.val = 3 then r7 else paid)
def r29 : Rule 5 := row
  (fun i => if i.val = 1 then some (4581/6100) else if i.val = 2 then some (0/1) else if i.val = 3 then some (7283/7320) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r28 else if i.val = 3 then r7 else paid)
def r30 : Rule 5 := row
  (fun i => if i.val = 1 then some (8339/30500) else if i.val = 2 then some (7283/12200) else none)
  (fun i => if i.val = 1 then r25 else if i.val = 2 then r29 else paid)
def r31 : Rule 5 := row
  (fun i => if i.val = 1 then some (25017/61000) else if i.val = 2 then some (36753/42700) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r24 else paid)
def r32 : Rule 5 := row
  (fun i => if i.val = 3 then some (32797/34160) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r33 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (269191/273280) else none)
  (fun i => if i.val = 2 then r32 else if i.val = 3 then r2 else paid)
def r34 : Rule 5 := row
  (fun i => if i.val = 2 then some (269191/683200) else none)
  (fun i => if i.val = 2 then r33 else paid)
def r35 : Rule 5 := row
  (fun i => if i.val = 2 then some (310183/427000) else if i.val = 3 then some (515143/683200) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r2 else paid)
def r36 : Rule 5 := row
  (fun i => if i.val = 1 then some (217261/854000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r37 : Rule 5 := row
  (fun i => if i.val = 1 then some (148941/854000) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 3 then r36 else paid)
def r38 : Rule 5 := row
  (fun i => if i.val = 1 then some (217261/854000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 3 then r36 else paid)
def r39 : Rule 5 := row
  (fun i => if i.val = 1 then some (80621/854000) else if i.val = 2 then some (4/25) else if i.val = 3 then some (2/5) else none)
  (fun i => if i.val = 1 then r35 else if i.val = 2 then r37 else if i.val = 3 then r38 else paid)
def r40 : Rule 5 := row
  (fun i => if i.val = 0 then some (219987/427000) else if i.val = 1 then some (39629/854000) else if i.val = 2 then some (3/25) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r34 else if i.val = 2 then r39 else paid)
def r41 : Rule 5 := row
  (fun i => if i.val = 2 then some (67927/170800) else if i.val = 3 then some (32521/39040) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r2 else paid)
def r42 : Rule 5 := row
  (fun i => if i.val = 1 then some (67927/341600) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r43 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (67927/170800) else if i.val = 3 then some (32521/39040) else none)
  (fun i => if i.val = 1 then r41 else if i.val = 2 then r42 else if i.val = 3 then r2 else paid)
def r44 : Rule 5 := row
  (fun i => if i.val = 3 then some (3693/4270) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r45 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (3693/4270) else none)
  (fun i => if i.val = 2 then r44 else if i.val = 3 then r0 else paid)
def r46 : Rule 5 := row
  (fun i => if i.val = 2 then some (13641/85400) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r47 : Rule 5 := row
  (fun i => if i.val = 1 then some (3897/6832) else if i.val = 2 then some (8517/85400) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r45 else if i.val = 3 then r46 else paid)
def r48 : Rule 5 := row
  (fun i => if i.val = 2 then some (9671/12810) else if i.val = 3 then some (577/17080) else none)
  (fun i => if i.val = 2 then r24 else if i.val = 3 then r7 else paid)
def r49 : Rule 5 := row
  (fun i => if i.val = 0 then some (352981/854000) else if i.val = 1 then some (271917/683200) else if i.val = 2 then some (39261/85400) else if i.val = 3 then some (10585/13664) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r43 else if i.val = 2 then r47 else if i.val = 3 then r48 else paid)
def r50 : Rule 5 := row
  (fun i => if i.val = 0 then some (273121/854000) else if i.val = 1 then some (500559/1708000) else if i.val = 2 then some (3993/17080) else none)
  (fun i => if i.val = 0 then r31 else if i.val = 1 then r40 else if i.val = 2 then r49 else paid)
def r51 : Rule 5 := row
  (fun i => if i.val = 2 then some (58589/106750) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r52 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 1 then r11 else if i.val = 2 then r26 else paid)
def r53 : Rule 5 := row
  (fun i => if i.val = 1 then some (51087/170800) else if i.val = 2 then some (2571/12200) else if i.val = 3 then some (3837/4270) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r11 else if i.val = 3 then r0 else paid)
def r54 : Rule 5 := row
  (fun i => if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 3 then r7 else paid)
def r55 : Rule 5 := row
  (fun i => if i.val = 1 then some (2571/12200) else if i.val = 2 then some (5031/21350) else if i.val = 3 then some (7857/8540) else none)
  (fun i => if i.val = 1 then r52 else if i.val = 2 then r53 else if i.val = 3 then r54 else paid)
def r56 : Rule 5 := row
  (fun i => if i.val = 1 then some (3303/12200) else if i.val = 2 then some (11319/24400) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r11 else paid)
def r57 : Rule 5 := row
  (fun i => if i.val = 1 then some (2571/12200) else if i.val = 2 then some (1971/4880) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r11 else if i.val = 3 then r56 else paid)
def r58 : Rule 5 := row
  (fun i => if i.val = 3 then some (601/1220) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r59 : Rule 5 := row
  (fun i => if i.val = 2 then some (1333/12200) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r60 : Rule 5 := row
  (fun i => if i.val = 2 then some (357/12200) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 2 then r58 else if i.val = 3 then r59 else paid)
def r61 : Rule 5 := row
  (fun i => if i.val = 1 then some (357/6100) else if i.val = 3 then some (5761/9760) else none)
  (fun i => if i.val = 1 then r1 else if i.val = 3 then r2 else paid)
def r62 : Rule 5 := row
  (fun i => if i.val = 2 then some (5761/24400) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r63 : Rule 5 := row
  (fun i => if i.val = 2 then some (5761/24400) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r62 else paid)
def r64 : Rule 5 := row
  (fun i => if i.val = 1 then some (357/6100) else if i.val = 2 then some (0/1) else if i.val = 3 then some (5761/9760) else none)
  (fun i => if i.val = 1 then r60 else if i.val = 2 then r61 else if i.val = 3 then r63 else paid)
def r65 : Rule 5 := row
  (fun i => if i.val = 2 then some (12087/24400) else if i.val = 3 then some (339/12200) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r2 else paid)
def r66 : Rule 5 := row
  (fun i => if i.val = 2 then some (12087/24400) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r65 else paid)
def r67 : Rule 5 := row
  (fun i => if i.val = 0 then some (189663/427000) else if i.val = 1 then some (607/1525) else if i.val = 2 then some (6213/24400) else if i.val = 3 then some (979/1220) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r57 else if i.val = 2 then r64 else if i.val = 3 then r66 else paid)
def r68 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else none)
  (fun i => if i.val = 1 then r26 else paid)
def r69 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r2 else if i.val = 3 then r11 else paid)
def r70 : Rule 5 := row
  (fun i => if i.val = 2 then some (2741/34160) else if i.val = 3 then some (321/17080) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r2 else paid)
def r71 : Rule 5 := row
  (fun i => if i.val = 2 then some (321/17080) else if i.val = 3 then some (2099/12810) else none)
  (fun i => if i.val = 2 then r69 else if i.val = 3 then r70 else paid)
def r72 : Rule 5 := row
  (fun i => if i.val = 2 then some (321/17080) else if i.val = 3 then some (6939/34160) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r2 else paid)
def r73 : Rule 5 := row
  (fun i => if i.val = 1 then some (3529/4575) else if i.val = 2 then some (2099/4270) else if i.val = 3 then some (321/17080) else none)
  (fun i => if i.val = 1 then r68 else if i.val = 2 then r72 else if i.val = 3 then r69 else paid)
def r74 : Rule 5 := row
  (fun i => if i.val = 1 then some (3529/4575) else if i.val = 2 then some (2099/4270) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 1 then r68 else if i.val = 2 then r71 else if i.val = 3 then r73 else paid)
def r75 : Rule 5 := row
  (fun i => if i.val = 0 then some (174303/427000) else if i.val = 1 then some (3993/10675) else if i.val = 2 then some (768/10675) else if i.val = 3 then some (1345/1708) else none)
  (fun i => if i.val = 0 then r51 else if i.val = 1 then r55 else if i.val = 2 then r67 else if i.val = 3 then r74 else paid)
def r76 : Rule 5 := row
  (fun i => if i.val = 0 then some (102773/427000) else if i.val = 1 then some (2703/17080) else if i.val = 2 then some (7153/17080) else none)
  (fun i => if i.val = 0 then r30 else if i.val = 1 then r50 else if i.val = 2 then r75 else paid)
def r77 : Rule 5 := row
  (fun i => if i.val = 0 then some (12989/85400) else if i.val = 1 then some (1351/6100) else none)
  (fun i => if i.val = 0 then r22 else if i.val = 1 then r76 else paid)
def r78 : Rule 5 := row
  (fun i => if i.val = 1 then some (256199/457500) else if i.val = 2 then some (84181/480375) else if i.val = 3 then some (415409/576450) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r6 else if i.val = 3 then r7 else paid)
def r79 : Rule 5 := row
  (fun i => if i.val = 1 then some (468481/3202500) else if i.val = 2 then some (165614/480375) else none)
  (fun i => if i.val = 1 then r4 else if i.val = 2 then r78 else paid)
def r80 : Rule 5 := row
  (fun i => if i.val = 2 then some (402599/915000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r81 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (19068601/38430000) else none)
  (fun i => if i.val = 1 then r80 else if i.val = 2 then r11 else paid)
def r82 : Rule 5 := row
  (fun i => if i.val = 1 then some (109801/3202500) else if i.val = 3 then some (1085799/1708000) else none)
  (fun i => if i.val = 1 then r1 else if i.val = 3 then r2 else paid)
def r83 : Rule 5 := row
  (fun i => if i.val = 1 then some (1837319/3843000) else if i.val = 2 then some (695411/25620000) else if i.val = 3 then some (18629383/23058000) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r82 else if i.val = 3 then r7 else paid)
def r84 : Rule 5 := row
  (fun i => if i.val = 1 then some (1837319/3843000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (18629383/23058000) else none)
  (fun i => if i.val = 1 then r81 else if i.val = 2 then r83 else if i.val = 3 then r7 else paid)
def r85 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (812519/1708000) else none)
  (fun i => if i.val = 1 then r79 else if i.val = 2 then r84 else paid)
def r86 : Rule 5 := row
  (fun i => if i.val = 1 then some (468481/3202500) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r87 : Rule 5 := row
  (fun i => if i.val = 2 then some (1050939/1220000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r88 : Rule 5 := row
  (fun i => if i.val = 1 then some (18080471/48037500) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r89 : Rule 5 := row
  (fun i => if i.val = 0 then some (901061/2287500) else if i.val = 1 then some (14237471/48037500) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 3 then r88 else paid)
def r90 : Rule 5 := row
  (fun i => if i.val = 0 then some (61597009/192150000) else if i.val = 1 then some (14285923/64050000) else if i.val = 2 then some (2818423/19215000) else if i.val = 3 then some (4355177/10248000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 2 then r89 else if i.val = 3 then r2 else paid)
def r91 : Rule 5 := row
  (fun i => if i.val = 0 then some (51349901/192150000) else if i.val = 1 then some (534601/3150000) else if i.val = 2 then some (2561777/19215000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r87 else if i.val = 2 then r90 else paid)
def r92 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 2 then r24 else paid)
def r93 : Rule 5 := row
  (fun i => if i.val = 0 then some (51349901/192150000) else if i.val = 1 then some (0/1) else if i.val = 2 then some (267728777/307440000) else none)
  (fun i => if i.val = 0 then r86 else if i.val = 1 then r91 else if i.val = 2 then r92 else paid)
def r94 : Rule 5 := row
  (fun i => if i.val = 2 then some (12919369/96075000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r95 : Rule 5 := row
  (fun i => if i.val = 1 then some (12919369/192150000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r96 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (12919369/96075000) else none)
  (fun i => if i.val = 1 then r94 else if i.val = 2 then r95 else paid)
def r97 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (238743139/864675000) else none)
  (fun i => if i.val = 1 then r96 else if i.val = 2 then r24 else paid)
def r98 : Rule 5 := row
  (fun i => if i.val = 3 then some (3117083/3202500) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r99 : Rule 5 := row
  (fun i => if i.val = 2 then some (5038583/32025000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r100 : Rule 5 := row
  (fun i => if i.val = 0 then some (901061/2287500) else if i.val = 2 then some (2476583/32025000) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r98 else if i.val = 3 then r99 else paid)
def r101 : Rule 5 := row
  (fun i => if i.val = 1 then some (103799/262500) else if i.val = 3 then some (1050939/1220000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 3 then r2 else paid)
def r102 : Rule 5 := row
  (fun i => if i.val = 0 then some (12065849/32025000) else if i.val = 1 then some (109801/3202500) else if i.val = 2 then some (321263/5337500) else if i.val = 3 then some (1085799/1708000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r100 else if i.val = 2 then r101 else if i.val = 3 then r2 else paid)
def r103 : Rule 5 := row
  (fun i => if i.val = 0 then some (2012999/5490000) else if i.val = 1 then some (192405961/288225000) else if i.val = 2 then some (1940129/128100000) else if i.val = 3 then some (40976263/43920000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r68 else if i.val = 2 then r102 else if i.val = 3 then r54 else paid)
def r104 : Rule 5 := row
  (fun i => if i.val = 0 then some (2012999/5490000) else if i.val = 1 then some (192405961/288225000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (40976263/43920000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r97 else if i.val = 2 then r103 else if i.val = 3 then r54 else paid)
def r105 : Rule 5 := row
  (fun i => if i.val = 0 then some (8088671/96075000) else if i.val = 1 then some (35172559/96075000) else if i.val = 2 then some (6030847/8540000) else none)
  (fun i => if i.val = 0 then r85 else if i.val = 1 then r93 else if i.val = 2 then r104 else paid)
def r106 : Rule 5 := row
  (fun i => if i.val = 2 then some (271043/427000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r107 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (804793/960750) else none)
  (fun i => if i.val = 1 then r106 else if i.val = 2 then r24 else paid)
def r108 : Rule 5 := row
  (fun i => if i.val = 0 then some (796457/3202500) else if i.val = 1 then some (131659/1143750) else if i.val = 2 then some (49283/70000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 2 then r11 else paid)
def r109 : Rule 5 := row
  (fun i => if i.val = 0 then some (131659/1143750) else if i.val = 1 then some (2139059/10675000) else if i.val = 2 then some (5554301/6405000) else none)
  (fun i => if i.val = 0 then r107 else if i.val = 1 then r108 else if i.val = 2 then r92 else paid)
def r110 : Rule 5 := row
  (fun i => if i.val = 2 then some (1445191/2135000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r111 : Rule 5 := row
  (fun i => if i.val = 0 then some (168869/533750) else none)
  (fun i => if i.val = 0 then r0 else paid)
def r112 : Rule 5 := row
  (fun i => if i.val = 0 then some (126169/533750) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 3 then r111 else paid)
def r113 : Rule 5 := row
  (fun i => if i.val = 0 then some (60857/320250) else if i.val = 1 then some (1785254/4003125) else if i.val = 2 then some (74222/800625) else if i.val = 3 then some (112339/213500) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 2 then r112 else if i.val = 3 then r2 else paid)
def r114 : Rule 5 := row
  (fun i => if i.val = 0 then some (131659/1143750) else if i.val = 1 then some (495116/1334375) else if i.val = 2 then some (149953/800625) else none)
  (fun i => if i.val = 0 then r110 else if i.val = 1 then r0 else if i.val = 2 then r113 else paid)
def r115 : Rule 5 := row
  (fun i => if i.val = 3 then some (42079/53375) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r116 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (42079/53375) else none)
  (fun i => if i.val = 2 then r115 else if i.val = 3 then r0 else paid)
def r117 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (154477/160125) else none)
  (fun i => if i.val = 2 then r116 else if i.val = 3 then r7 else paid)
def r118 : Rule 5 := row
  (fun i => if i.val = 0 then some (89466/1334375) else if i.val = 2 then some (154477/266875) else none)
  (fun i => if i.val = 0 then r4 else if i.val = 2 then r117 else paid)
def r119 : Rule 5 := row
  (fun i => if i.val = 2 then some (4865243/8006250) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r120 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (4865243/8006250) else none)
  (fun i => if i.val = 0 then r119 else if i.val = 2 then r0 else paid)
def r121 : Rule 5 := row
  (fun i => if i.val = 2 then some (2260054/4003125) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r122 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else none)
  (fun i => if i.val = 0 then r0 else paid)
def r123 : Rule 5 := row
  (fun i => if i.val = 3 then some (400061/800625) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r124 : Rule 5 := row
  (fun i => if i.val = 2 then some (800122/4003125) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r125 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (400061/800625) else none)
  (fun i => if i.val = 2 then r123 else if i.val = 3 then r124 else paid)
def r126 : Rule 5 := row
  (fun i => if i.val = 2 then some (280093/2668750) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r127 : Rule 5 := row
  (fun i => if i.val = 0 then some (870774/1334375) else if i.val = 2 then some (59984/1334375) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r125 else if i.val = 3 then r126 else paid)
def r128 : Rule 5 := row
  (fun i => if i.val = 2 then some (1520936/2401875) else if i.val = 3 then some (100141/800625) else none)
  (fun i => if i.val = 2 then r24 else if i.val = 3 then r7 else paid)
def r129 : Rule 5 := row
  (fun i => if i.val = 0 then some (1069023/2135000) else if i.val = 1 then some (2320541/8006250) else if i.val = 2 then some (540359/1334375) else if i.val = 3 then some (753859/1067500) else none)
  (fun i => if i.val = 0 then r120 else if i.val = 1 then r121 else if i.val = 2 then r127 else if i.val = 3 then r128 else paid)
def r130 : Rule 5 := row
  (fun i => if i.val = 0 then some (1691219/5337500) else if i.val = 1 then some (1279477/8006250) else if i.val = 2 then some (260266/800625) else none)
  (fun i => if i.val = 0 then r114 else if i.val = 1 then r118 else if i.val = 2 then r129 else paid)
def r131 : Rule 5 := row
  (fun i => if i.val = 2 then some (1521439/2668750) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r132 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (4723939/8006250) else none)
  (fun i => if i.val = 0 then r131 else if i.val = 2 then r24 else paid)
def r133 : Rule 5 := row
  (fun i => if i.val = 0 then some (417341/762500) else if i.val = 2 then some (343939/1601250) else if i.val = 3 then some (1624939/1921500) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r11 else if i.val = 3 then r7 else paid)
def r134 : Rule 5 := row
  (fun i => if i.val = 1 then some (984439/4270000) else if i.val = 2 then some (40361/2562000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r135 : Rule 5 := row
  (fun i => if i.val = 1 then some (984439/4270000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r134 else paid)
def r136 : Rule 5 := row
  (fun i => if i.val = 0 then some (13730579/21350000) else if i.val = 1 then some (0/1) else if i.val = 2 then some (984439/2135000) else if i.val = 3 then some (4827439/5124000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r133 else if i.val = 2 then r135 else if i.val = 3 then r54 else paid)
def r137 : Rule 5 := row
  (fun i => if i.val = 2 then some (27857/533750) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r138 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (412157/2135000) else none)
  (fun i => if i.val = 1 then r137 else if i.val = 2 then r11 else paid)
def r139 : Rule 5 := row
  (fun i => if i.val = 3 then some (87739/160125) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r140 : Rule 5 := row
  (fun i => if i.val = 1 then some (155957/533750) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r141 : Rule 5 := row
  (fun i => if i.val = 0 then some (780798/1334375) else if i.val = 1 then some (27857/533750) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r139 else if i.val = 3 then r140 else paid)
def r142 : Rule 5 := row
  (fun i => if i.val = 1 then some (476207/1067500) else if i.val = 2 then some (2/25) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r0 else paid)
def r143 : Rule 5 := row
  (fun i => if i.val = 0 then some (870774/1334375) else if i.val = 1 then some (412157/1067500) else if i.val = 2 then some (0/1) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r26 else if i.val = 2 then r141 else if i.val = 3 then r142 else paid)
def r144 : Rule 5 := row
  (fun i => if i.val = 1 then some (220007/533750) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r145 : Rule 5 := row
  (fun i => if i.val = 1 then some (127058/266875) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r144 else paid)
def r146 : Rule 5 := row
  (fun i => if i.val = 1 then some (476207/1067500) else if i.val = 2 then some (3/50) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r145 else paid)
def r147 : Rule 5 := row
  (fun i => if i.val = 0 then some (870774/1334375) else if i.val = 1 then some (412157/1067500) else if i.val = 2 then some (0/1) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r138 else if i.val = 2 then r143 else if i.val = 3 then r146 else paid)
def r148 : Rule 5 := row
  (fun i => if i.val = 1 then some (476207/1067500) else if i.val = 2 then some (8/15) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r24 else if i.val = 3 then r7 else paid)
def r149 : Rule 5 := row
  (fun i => if i.val = 0 then some (5525067/10675000) else if i.val = 1 then some (536089/2135000) else if i.val = 2 then some (9/25) else if i.val = 3 then some (13/20) else none)
  (fun i => if i.val = 0 then r132 else if i.val = 1 then r136 else if i.val = 2 then r147 else if i.val = 3 then r148 else paid)
def r150 : Rule 5 := row
  (fun i => if i.val = 0 then some (1661227/5337500) else if i.val = 1 then some (14996/1334375) else if i.val = 2 then some (2/5) else none)
  (fun i => if i.val = 0 then r109 else if i.val = 1 then r130 else if i.val = 2 then r149 else paid)
def r151 : Rule 5 := row
  (fun i => if i.val = 1 then some (23411623/32025000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r152 : Rule 5 := row
  (fun i => if i.val = 1 then some (23907881/32025000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r151 else paid)
def r153 : Rule 5 := row
  (fun i => if i.val = 1 then some (5593697/8006250) else if i.val = 2 then some (511031/10675000) else if i.val = 3 then some (264672/266875) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r152 else if i.val = 3 then r7 else paid)
def r154 : Rule 5 := row
  (fun i => if i.val = 2 then some (1533093/21350000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r155 : Rule 5 := row
  (fun i => if i.val = 0 then some (381781/3050000) else if i.val = 2 then some (330081/4270000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r0 else paid)
def r156 : Rule 5 := row
  (fun i => if i.val = 0 then some (381781/3050000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r154 else if i.val = 2 then r155 else paid)
def r157 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (8835851/12009375) else if i.val = 2 then some (381781/1525000) else if i.val = 3 then some (2128391/2135000) else none)
  (fun i => if i.val = 0 then r153 else if i.val = 1 then r68 else if i.val = 2 then r156 else if i.val = 3 then r54 else paid)
def r158 : Rule 5 := row
  (fun i => if i.val = 3 then some (60729/85400) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r159 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (60729/85400) else none)
  (fun i => if i.val = 2 then r158 else if i.val = 3 then r0 else paid)
def r160 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (487729/512400) else none)
  (fun i => if i.val = 2 then r159 else if i.val = 3 then r7 else paid)
def r161 : Rule 5 := row
  (fun i => if i.val = 1 then some (3289931/25620000) else if i.val = 2 then some (3289931/25620000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r162 : Rule 5 := row
  (fun i => if i.val = 1 then some (3289931/25620000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 1 then r11 else if i.val = 2 then r161 else paid)
def r163 : Rule 5 := row
  (fun i => if i.val = 0 then some (16082491/24400000) else if i.val = 1 then some (1085797/25620000) else if i.val = 2 then some (1102067/6405000) else if i.val = 3 then some (39166073/40992000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r160 else if i.val = 2 then r162 else if i.val = 3 then r54 else paid)
def r164 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (3289931/25620000) else none)
  (fun i => if i.val = 1 then r161 else if i.val = 2 then r26 else paid)
def r165 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 1 then r162 else if i.val = 2 then r164 else paid)
def r166 : Rule 5 := row
  (fun i => if i.val = 0 then some (16082491/24400000) else if i.val = 1 then some (0/1) else if i.val = 2 then some (1102067/6405000) else if i.val = 3 then some (39166073/40992000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r163 else if i.val = 2 then r165 else if i.val = 3 then r54 else paid)
def r167 : Rule 5 := row
  (fun i => if i.val = 1 then some (23692379/32025000) else if i.val = 2 then some (136737/2668750) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r0 else paid)
def r168 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (72004399/96075000) else if i.val = 2 then some (26807433/85400000) else none)
  (fun i => if i.val = 0 then r167 else if i.val = 1 then r68 else if i.val = 2 then r11 else paid)
def r169 : Rule 5 := row
  (fun i => if i.val = 3 then some (2103821/2135000) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r170 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (2103821/2135000) else none)
  (fun i => if i.val = 2 then r169 else if i.val = 3 then r0 else paid)
def r171 : Rule 5 := row
  (fun i => if i.val = 1 then some (8571179/42700000) else if i.val = 2 then some (1026539/18300000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r172 : Rule 5 := row
  (fun i => if i.val = 1 then some (1928959/8540000) else if i.val = 2 then some (65989913/170800000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r11 else paid)
def r173 : Rule 5 := row
  (fun i => if i.val = 0 then some (4573369/6832000) else if i.val = 1 then some (1026539/18300000) else if i.val = 2 then some (4631941/21350000) else if i.val = 3 then some (5437153/12810000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r170 else if i.val = 2 then r171 else if i.val = 3 then r172 else paid)
def r174 : Rule 5 := row
  (fun i => if i.val = 1 then some (1026539/18300000) else if i.val = 2 then some (3289931/25620000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r175 : Rule 5 := row
  (fun i => if i.val = 1 then some (4631941/42700000) else if i.val = 2 then some (1026539/18300000) else none)
  (fun i => if i.val = 1 then r174 else if i.val = 2 then r26 else paid)
def r176 : Rule 5 := row
  (fun i => if i.val = 1 then some (5786877/34160000) else if i.val = 2 then some (65989913/170800000) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r11 else paid)
def r177 : Rule 5 := row
  (fun i => if i.val = 0 then some (4573369/6832000) else if i.val = 1 then some (0/1) else if i.val = 2 then some (4631941/21350000) else if i.val = 3 then some (5437153/12810000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r173 else if i.val = 2 then r175 else if i.val = 3 then r176 else paid)
def r178 : Rule 5 := row
  (fun i => if i.val = 1 then some (22765117/32025000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r179 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (22765117/32025000) else none)
  (fun i => if i.val = 0 then r178 else if i.val = 1 then r0 else paid)
def r180 : Rule 5 := row
  (fun i => if i.val = 1 then some (5304309/21350000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r181 : Rule 5 := row
  (fun i => if i.val = 1 then some (17777/366000) else if i.val = 2 then some (11301281/32025000) else if i.val = 3 then some (400061/800625) else none)
  (fun i => if i.val = 1 then r169 else if i.val = 2 then r0 else if i.val = 3 then r180 else paid)
def r182 : Rule 5 := row
  (fun i => if i.val = 1 then some (13985281/85400000) else none)
  (fun i => if i.val = 1 then r26 else paid)
def r183 : Rule 5 := row
  (fun i => if i.val = 0 then some (56685201/85400000) else if i.val = 1 then some (137689/6100000) else if i.val = 2 then some (7212913/21350000) else if i.val = 3 then some (149111/427000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r181 else if i.val = 2 then r0 else if i.val = 3 then r182 else paid)
def r184 : Rule 5 := row
  (fun i => if i.val = 3 then some (745691/800625) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r185 : Rule 5 := row
  (fun i => if i.val = 1 then some (2305703/16012500) else if i.val = 3 then some (859223/1220000) else none)
  (fun i => if i.val = 1 then r184 else if i.val = 3 then r2 else paid)
def r186 : Rule 5 := row
  (fun i => if i.val = 1 then some (380234/1334375) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r187 : Rule 5 := row
  (fun i => if i.val = 0 then some (780798/1334375) else if i.val = 1 then some (59984/1334375) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r123 else if i.val = 3 then r186 else paid)
def r188 : Rule 5 := row
  (fun i => if i.val = 0 then some (418863/2135000) else if i.val = 1 then some (1384023/5337500) else if i.val = 3 then some (4166977/6405000) else none)
  (fun i => if i.val = 0 then r185 else if i.val = 1 then r187 else if i.val = 3 then r7 else paid)
def r189 : Rule 5 := row
  (fun i => if i.val = 1 then some (1775101/2401875) else if i.val = 3 then some (146399/3202500) else none)
  (fun i => if i.val = 1 then r68 else if i.val = 3 then r7 else paid)
def r190 : Rule 5 := row
  (fun i => if i.val = 0 then some (4123593/8540000) else if i.val = 1 then some (5149757/10675000) else if i.val = 2 then some (515789/5337500) else if i.val = 3 then some (3269601/4270000) else none)
  (fun i => if i.val = 0 then r179 else if i.val = 1 then r183 else if i.val = 2 then r188 else if i.val = 3 then r189 else paid)
def r191 : Rule 5 := row
  (fun i => if i.val = 3 then some (381587/5337500) else none)
  (fun i => if i.val = 3 then r2 else paid)
def r192 : Rule 5 := row
  (fun i => if i.val = 2 then some (7291517/85400000) else if i.val = 3 then some (9489/683200) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r193 : Rule 5 := row
  (fun i => if i.val = 2 then some (7291517/85400000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r192 else paid)
def r194 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (7291517/42700000) else none)
  (fun i => if i.val = 2 then r191 else if i.val = 3 then r193 else paid)
def r195 : Rule 5 := row
  (fun i => if i.val = 3 then some (1557527/21350000) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r196 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (3408883/21350000) else none)
  (fun i => if i.val = 2 then r195 else if i.val = 3 then r2 else paid)
def r197 : Rule 5 := row
  (fun i => if i.val = 2 then some (1557527/21350000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r198 : Rule 5 := row
  (fun i => if i.val = 2 then some (3408883/10675000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r197 else paid)
def r199 : Rule 5 := row
  (fun i => if i.val = 2 then some (3408883/10675000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r196 else if i.val = 3 then r198 else paid)
def r200 : Rule 5 := row
  (fun i => if i.val = 1 then some (1775101/2401875) else if i.val = 2 then some (12903537/42700000) else if i.val = 3 then some (146399/3202500) else none)
  (fun i => if i.val = 1 then r68 else if i.val = 2 then r194 else if i.val = 3 then r199 else paid)
def r201 : Rule 5 := row
  (fun i => if i.val = 0 then some (4123593/8540000) else if i.val = 1 then some (6372473/12810000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (3269601/4270000) else none)
  (fun i => if i.val = 0 then r168 else if i.val = 1 then r177 else if i.val = 2 then r190 else if i.val = 3 then r200 else paid)
def r202 : Rule 5 := row
  (fun i => if i.val = 2 then some (146129/1708000) else if i.val = 3 then some (146129/1708000) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r203 : Rule 5 := row
  (fun i => if i.val = 2 then some (146129/1708000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r2 else if i.val = 3 then r202 else paid)
def r204 : Rule 5 := row
  (fun i => if i.val = 2 then some (60729/854000) else if i.val = 3 then some (24671/854000) else none)
  (fun i => if i.val = 2 then r7 else if i.val = 3 then r203 else paid)
def r205 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (146129/1708000) else none)
  (fun i => if i.val = 2 then r202 else if i.val = 3 then r11 else paid)
def r206 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r203 else if i.val = 3 then r205 else paid)
def r207 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (24671/854000) else none)
  (fun i => if i.val = 2 then r204 else if i.val = 3 then r206 else paid)
def r208 : Rule 5 := row
  (fun i => if i.val = 2 then some (1/10) else if i.val = 3 then some (60729/854000) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r209 : Rule 5 := row
  (fun i => if i.val = 2 then some (60729/854000) else if i.val = 3 then some (74013/1708000) else none)
  (fun i => if i.val = 2 then r2 else if i.val = 3 then r208 else paid)
def r210 : Rule 5 := row
  (fun i => if i.val = 2 then some (60729/854000) else if i.val = 3 then some (146129/1708000) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r211 : Rule 5 := row
  (fun i => if i.val = 2 then some (74013/3416000) else if i.val = 3 then some (60729/854000) else none)
  (fun i => if i.val = 2 then r210 else if i.val = 3 then r11 else paid)
def r212 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (74013/1708000) else none)
  (fun i => if i.val = 2 then r209 else if i.val = 3 then r211 else paid)
def r213 : Rule 5 := row
  (fun i => if i.val = 2 then some (60729/854000) else if i.val = 3 then some (110071/854000) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r214 : Rule 5 := row
  (fun i => if i.val = 2 then some (74013/854000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r215 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (110071/854000) else none)
  (fun i => if i.val = 2 then r213 else if i.val = 3 then r214 else paid)
def r216 : Rule 5 := row
  (fun i => if i.val = 1 then some (1134601/1601250) else if i.val = 2 then some (24671/427000) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r11 else paid)
def r217 : Rule 5 := row
  (fun i => if i.val = 1 then some (1775101/2401875) else if i.val = 2 then some (110071/427000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 1 then r68 else if i.val = 2 then r215 else if i.val = 3 then r216 else paid)
def r218 : Rule 5 := row
  (fun i => if i.val = 1 then some (1775101/2401875) else if i.val = 2 then some (110071/427000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 1 then r68 else if i.val = 2 then r212 else if i.val = 3 then r217 else paid)
def r219 : Rule 5 := row
  (fun i => if i.val = 1 then some (1775101/2401875) else if i.val = 2 then some (110071/427000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 1 then r68 else if i.val = 2 then r207 else if i.val = 3 then r218 else paid)
def r220 : Rule 5 := row
  (fun i => if i.val = 0 then some (1261173/2668750) else if i.val = 1 then some (6372473/12810000) else if i.val = 2 then some (146399/5337500) else if i.val = 3 then some (4/5) else none)
  (fun i => if i.val = 0 then r157 else if i.val = 1 then r166 else if i.val = 2 then r201 else if i.val = 3 then r219 else paid)
def r221 : Rule 5 := row
  (fun i => if i.val = 0 then some (7624957/32025000) else if i.val = 1 then some (274229/1067500) else if i.val = 2 then some (487729/854000) else none)
  (fun i => if i.val = 0 then r105 else if i.val = 1 then r150 else if i.val = 2 then r220 else paid)
def r222 : Rule 5 := row
  (fun i => if i.val = 0 then some (2422181/21350000) else if i.val = 1 then some (786899/3202500) else none)
  (fun i => if i.val = 0 then r77 else if i.val = 1 then r221 else paid)
def r223 : Rule 5 := row
  (fun i => if i.val = 3 then some (175089584/178411275) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r224 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (175089584/178411275) else none)
  (fun i => if i.val = 2 then r223 else if i.val = 3 then r0 else paid)
def r225 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (1067145959/1070467650) else none)
  (fun i => if i.val = 2 then r224 else if i.val = 3 then r7 else paid)
def r226 : Rule 5 := row
  (fun i => if i.val = 1 then some (98474371/1982347500) else if i.val = 2 then some (1067145959/1784112750) else none)
  (fun i => if i.val = 1 then r4 else if i.val = 2 then r225 else paid)
def r227 : Rule 5 := row
  (fun i => if i.val = 1 then some (326390998/1486760625) else if i.val = 3 then some (472441709/475763400) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 3 then r2 else paid)
def r228 : Rule 5 := row
  (fun i => if i.val = 1 then some (4564006949/8920563750) else if i.val = 2 then some (0/1) else if i.val = 3 then some (1067145959/1070467650) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r227 else if i.val = 3 then r7 else paid)
def r229 : Rule 5 := row
  (fun i => if i.val = 1 then some (4564006949/8920563750) else if i.val = 2 then some (0/1) else if i.val = 3 then some (1067145959/1070467650) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r228 else if i.val = 3 then r7 else paid)
def r230 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (1067145959/1784112750) else none)
  (fun i => if i.val = 1 then r226 else if i.val = 2 then r229 else paid)
def r231 : Rule 5 := row
  (fun i => if i.val = 2 then some (8897368/99117375) else if i.val = 3 then some (7026613/13215650) else none)
  (fun i => if i.val = 2 then r1 else if i.val = 3 then r2 else paid)
def r232 : Rule 5 := row
  (fun i => if i.val = 2 then some (18855497/99117375) else none)
  (fun i => if i.val = 2 then r231 else paid)
def r233 : Rule 5 := row
  (fun i => if i.val = 1 then some (98474371/1982347500) else if i.val = 2 then some (31086577/50974650) else none)
  (fun i => if i.val = 1 then r232 else if i.val = 2 then r24 else paid)
def r234 : Rule 5 := row
  (fun i => if i.val = 2 then some (743716121/1057252000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r235 : Rule 5 := row
  (fun i => if i.val = 1 then some (1335777241/3964695000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r236 : Rule 5 := row
  (fun i => if i.val = 0 then some (947887079/1982347500) else if i.val = 1 then some (1018601641/3964695000) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 3 then r235 else paid)
def r237 : Rule 5 := row
  (fun i => if i.val = 1 then some (1335777241/3964695000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 3 then r235 else paid)
def r238 : Rule 5 := row
  (fun i => if i.val = 0 then some (789299279/1982347500) else if i.val = 1 then some (701426041/3964695000) else if i.val = 2 then some (4/25) else if i.val = 3 then some (2/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 2 then r236 else if i.val = 3 then r237 else paid)
def r239 : Rule 5 := row
  (fun i => if i.val = 0 then some (694146599/1982347500) else if i.val = 1 then some (511120681/3964695000) else if i.val = 2 then some (3/25) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r234 else if i.val = 2 then r238 else paid)
def r240 : Rule 5 := row
  (fun i => if i.val = 2 then some (563771261/991173750) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r241 : Rule 5 := row
  (fun i => if i.val = 2 then some (6847817621/11894085000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r242 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (6847817621/11894085000) else none)
  (fun i => if i.val = 1 then r241 else if i.val = 2 then r0 else paid)
def r243 : Rule 5 := row
  (fun i => if i.val = 3 then some (21882422/33039125) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r244 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (21882422/33039125) else none)
  (fun i => if i.val = 2 then r243 else if i.val = 3 then r0 else paid)
def r245 : Rule 5 := row
  (fun i => if i.val = 2 then some (85470741/660782500) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r246 : Rule 5 := row
  (fun i => if i.val = 0 then some (947887079/1982347500) else if i.val = 1 then some (814055427/1321565000) else if i.val = 2 then some (45823791/660782500) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r26 else if i.val = 2 then r244 else if i.val = 3 then r245 else paid)
def r247 : Rule 5 := row
  (fun i => if i.val = 0 then some (773249191/2378817000) else if i.val = 1 then some (1589517721/3171756000) else if i.val = 2 then some (1821076519/5947042500) else if i.val = 3 then some (16257932681/19030536000) else none)
  (fun i => if i.val = 0 then r240 else if i.val = 1 then r242 else if i.val = 2 then r246 else if i.val = 3 then r54 else paid)
def r248 : Rule 5 := row
  (fun i => if i.val = 0 then some (1927259527/11894085000) else if i.val = 1 then some (2237620067/7929390000) else if i.val = 2 then some (484746607/1189408500) else none)
  (fun i => if i.val = 0 then r233 else if i.val = 1 then r239 else if i.val = 2 then r247 else paid)
def r249 : Rule 5 := row
  (fun i => if i.val = 1 then some (64463736601/285458040000) else if i.val = 2 then some (968974893/5286260000) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r11 else paid)
def r250 : Rule 5 := row
  (fun i => if i.val = 1 then some (968974893/5286260000) else if i.val = 2 then some (12139092379/107046765000) else none)
  (fun i => if i.val = 1 then r52 else if i.val = 2 then r249 else paid)
def r251 : Rule 5 := row
  (fun i => if i.val = 1 then some (968974893/5286260000) else if i.val = 2 then some (4225805779/13593240000) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r11 else paid)
def r252 : Rule 5 := row
  (fun i => if i.val = 3 then some (183018974/297352125) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r253 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (183018974/297352125) else none)
  (fun i => if i.val = 2 then r252 else if i.val = 3 then r0 else paid)
def r254 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 3 then some (678605849/792939000) else none)
  (fun i => if i.val = 1 then r252 else if i.val = 3 then r2 else paid)
def r255 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (0/1) else if i.val = 3 then some (678605849/792939000) else none)
  (fun i => if i.val = 1 then r253 else if i.val = 2 then r254 else if i.val = 3 then r2 else paid)
def r256 : Rule 5 := row
  (fun i => if i.val = 0 then some (9456108661/23788170000) else if i.val = 1 then some (12139092379/35682255000) else if i.val = 2 then some (968974893/5286260000) else if i.val = 3 then some (34239482113/38061072000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r251 else if i.val = 2 then r255 else if i.val = 3 then r54 else paid)
def r257 : Rule 5 := row
  (fun i => if i.val = 0 then some (9456108661/23788170000) else if i.val = 1 then some (12139092379/35682255000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (34239482113/38061072000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r250 else if i.val = 2 then r256 else if i.val = 3 then r54 else paid)
def r258 : Rule 5 := row
  (fun i => if i.val = 0 then some (53871173/339831000) else if i.val = 1 then some (3480706/495586875) else if i.val = 2 then some (5685126551/9515268000) else none)
  (fun i => if i.val = 0 then r230 else if i.val = 1 then r248 else if i.val = 2 then r257 else paid)
def r259 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (197750761/297352125) else none)
  (fun i => if i.val = 1 then r232 else if i.val = 2 then r24 else paid)
def r260 : Rule 5 := row
  (fun i => if i.val = 2 then some (210547623/264313000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r261 : Rule 5 := row
  (fun i => if i.val = 1 then some (358562903/991173750) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r262 : Rule 5 := row
  (fun i => if i.val = 0 then some (212353177/495586875) else if i.val = 1 then some (279269003/991173750) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 3 then r261 else paid)
def r263 : Rule 5 := row
  (fun i => if i.val = 1 then some (358562903/991173750) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 3 then r261 else paid)
def r264 : Rule 5 := row
  (fun i => if i.val = 0 then some (172706227/495586875) else if i.val = 1 then some (199975103/991173750) else if i.val = 2 then some (4/25) else if i.val = 3 then some (2/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 2 then r262 else if i.val = 3 then r263 else paid)
def r265 : Rule 5 := row
  (fun i => if i.val = 0 then some (148918057/495586875) else if i.val = 1 then some (152398763/991173750) else if i.val = 2 then some (3/25) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r260 else if i.val = 2 then r264 else paid)
def r266 : Rule 5 := row
  (fun i => if i.val = 3 then some (295416169/297352125) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r267 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (295416169/297352125) else none)
  (fun i => if i.val = 2 then r266 else if i.val = 3 then r0 else paid)
def r268 : Rule 5 := row
  (fun i => if i.val = 2 then some (177443297/991173750) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r269 : Rule 5 := row
  (fun i => if i.val = 0 then some (212353177/495586875) else if i.val = 1 then some (89447632/165195625) else if i.val = 2 then some (58986436/495586875) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r26 else if i.val = 2 then r267 else if i.val = 3 then r268 else paid)
def r270 : Rule 5 := row
  (fun i => if i.val = 0 then some (1237366009/2973521250) else if i.val = 1 then some (421998023/792939000) else if i.val = 2 then some (36753053/1486760625) else if i.val = 3 then some (4482999247/4757634000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r26 else if i.val = 2 then r269 else if i.val = 3 then r54 else paid)
def r271 : Rule 5 := row
  (fun i => if i.val = 0 then some (152398763/991173750) else if i.val = 1 then some (145437351/660782500) else if i.val = 2 then some (39008486/59470425) else none)
  (fun i => if i.val = 0 then r259 else if i.val = 1 then r265 else if i.val = 2 then r270 else paid)
def r272 : Rule 5 := row
  (fun i => if i.val = 2 then some (469495371/528626000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r273 : Rule 5 := row
  (fun i => if i.val = 0 then some (1103688587/3964695000) else if i.val = 1 then some (1588637741/3964695000) else if i.val = 3 then some (2169423/5286260) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 3 then r0 else paid)
def r274 : Rule 5 := row
  (fun i => if i.val = 0 then some (1103688587/3964695000) else if i.val = 1 then some (1588637741/3964695000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (32939569/42290080) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 2 then r273 else if i.val = 3 then r2 else paid)
def r275 : Rule 5 := row
  (fun i => if i.val = 0 then some (152398763/991173750) else if i.val = 1 then some (78181729/283192500) else if i.val = 2 then some (32939569/105725200) else none)
  (fun i => if i.val = 0 then r272 else if i.val = 1 then r0 else if i.val = 2 then r274 else paid)
def r276 : Rule 5 := row
  (fun i => if i.val = 2 then some (16215771/37759000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r277 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (63414521/84957750) else none)
  (fun i => if i.val = 0 then r276 else if i.val = 2 then r24 else paid)
def r278 : Rule 5 := row
  (fun i => if i.val = 0 then some (2104166579/3964695000) else if i.val = 2 then some (84921833/1982347500) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r11 else paid)
def r279 : Rule 5 := row
  (fun i => if i.val = 0 then some (2104166579/3964695000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r278 else paid)
def r280 : Rule 5 := row
  (fun i => if i.val = 0 then some (242474577/1321565000) else if i.val = 1 then some (152398763/991173750) else if i.val = 2 then some (919546559/1189408500) else none)
  (fun i => if i.val = 0 then r275 else if i.val = 1 then r277 else if i.val = 2 then r279 else paid)
def r281 : Rule 5 := row
  (fun i => if i.val = 1 then some (323364637/660782500) else if i.val = 2 then some (45918383/141596250) else if i.val = 3 then some (159195383/169915500) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r11 else if i.val = 3 then r7 else paid)
def r282 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (1514709093/2643130000) else if i.val = 2 then some (215833883/424788750) else if i.val = 3 then some (442387883/453108000) else none)
  (fun i => if i.val = 0 then r281 else if i.val = 1 then r26 else if i.val = 2 then r24 else if i.val = 3 then r54 else paid)
def r283 : Rule 5 := row
  (fun i => if i.val = 0 then some (323364637/660782500) else if i.val = 2 then some (418228931/991173750) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r11 else paid)
def r284 : Rule 5 := row
  (fun i => if i.val = 0 then some (1417908843/2643130000) else if i.val = 1 then some (0/1) else if i.val = 2 then some (1607637431/2973521250) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r283 else if i.val = 2 then r24 else paid)
def r285 : Rule 5 := row
  (fun i => if i.val = 2 then some (10215529/47198750) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r286 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (44198629/188795000) else none)
  (fun i => if i.val = 0 then r285 else if i.val = 2 then r11 else paid)
def r287 : Rule 5 := row
  (fun i => if i.val = 0 then some (21543229/47198750) else none)
  (fun i => if i.val = 0 then r0 else paid)
def r288 : Rule 5 := row
  (fun i => if i.val = 0 then some (10215529/47198750) else if i.val = 1 then some (59954414/165195625) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 3 then r287 else paid)
def r289 : Rule 5 := row
  (fun i => if i.val = 0 then some (49862479/94397500) else if i.val = 2 then some (2/25) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r0 else paid)
def r290 : Rule 5 := row
  (fun i => if i.val = 0 then some (44198629/94397500) else if i.val = 1 then some (89447632/165195625) else if i.val = 2 then some (0/1) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r26 else if i.val = 2 then r288 else if i.val = 3 then r289 else paid)
def r291 : Rule 5 := row
  (fun i => if i.val = 0 then some (49862479/94397500) else if i.val = 2 then some (3/50) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r11 else paid)
def r292 : Rule 5 := row
  (fun i => if i.val = 0 then some (44198629/94397500) else if i.val = 1 then some (89447632/165195625) else if i.val = 2 then some (0/1) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r286 else if i.val = 1 then r26 else if i.val = 2 then r290 else if i.val = 3 then r291 else paid)
def r293 : Rule 5 := row
  (fun i => if i.val = 0 then some (49862479/94397500) else if i.val = 2 then some (8/15) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r24 else if i.val = 3 then r7 else paid)
def r294 : Rule 5 := row
  (fun i => if i.val = 0 then some (62909933/188795000) else if i.val = 1 then some (537169781/1321565000) else if i.val = 2 then some (9/25) else if i.val = 3 then some (13/20) else none)
  (fun i => if i.val = 0 then r282 else if i.val = 1 then r284 else if i.val = 2 then r292 else if i.val = 3 then r293 else paid)
def r295 : Rule 5 := row
  (fun i => if i.val = 0 then some (16172871/165195625) else if i.val = 1 then some (113091609/660782500) else if i.val = 2 then some (2/5) else none)
  (fun i => if i.val = 0 then r271 else if i.val = 1 then r280 else if i.val = 2 then r294 else paid)
def r296 : Rule 5 := row
  (fun i => if i.val = 2 then some (1521170821/107046765000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r297 : Rule 5 := row
  (fun i => if i.val = 2 then some (1521170821/71364510000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r298 : Rule 5 := row
  (fun i => if i.val = 0 then some (10399606519/122339160000) else if i.val = 2 then some (12125575813/171274824000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r0 else paid)
def r299 : Rule 5 := row
  (fun i => if i.val = 0 then some (10399606519/122339160000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r297 else if i.val = 2 then r298 else paid)
def r300 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (10399606519/61169580000) else none)
  (fun i => if i.val = 0 then r296 else if i.val = 2 then r299 else paid)
def r301 : Rule 5 := row
  (fun i => if i.val = 1 then some (18763308659/214093530000) else if i.val = 2 then some (18763308659/214093530000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r302 : Rule 5 := row
  (fun i => if i.val = 1 then some (18763308659/214093530000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 1 then r11 else if i.val = 2 then r301 else paid)
def r303 : Rule 5 := row
  (fun i => if i.val = 1 then some (55897553/3509730000) else if i.val = 2 then some (365560903/2548732500) else none)
  (fun i => if i.val = 1 then r24 else if i.val = 2 then r302 else paid)
def r304 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (18763308659/214093530000) else none)
  (fun i => if i.val = 1 then r301 else if i.val = 2 then r26 else paid)
def r305 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 1 then r302 else if i.val = 2 then r304 else paid)
def r306 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (365560903/2548732500) else none)
  (fun i => if i.val = 1 then r303 else if i.val = 2 then r305 else paid)
def r307 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (69754903991/285458040000) else none)
  (fun i => if i.val = 0 then r297 else if i.val = 2 then r11 else paid)
def r308 : Rule 5 := row
  (fun i => if i.val = 1 then some (6823373317/42818706000) else if i.val = 2 then some (55897553/3509730000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r309 : Rule 5 := row
  (fun i => if i.val = 1 then some (55897553/3509730000) else if i.val = 2 then some (365560903/1699155000) else none)
  (fun i => if i.val = 1 then r11 else if i.val = 2 then r308 else paid)
def r310 : Rule 5 := row
  (fun i => if i.val = 1 then some (55897553/3509730000) else if i.val = 2 then some (18763308659/214093530000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r311 : Rule 5 := row
  (fun i => if i.val = 1 then some (365560903/3398310000) else if i.val = 2 then some (55897553/3509730000) else none)
  (fun i => if i.val = 1 then r310 else if i.val = 2 then r26 else paid)
def r312 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (365560903/1699155000) else none)
  (fun i => if i.val = 1 then r309 else if i.val = 2 then r311 else paid)
def r313 : Rule 5 := row
  (fun i => if i.val = 1 then some (55897553/3509730000) else if i.val = 2 then some (64823982437/214093530000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r314 : Rule 5 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (64823982437/214093530000) else none)
  (fun i => if i.val = 1 then r313 else if i.val = 2 then r0 else paid)
def r315 : Rule 5 := row
  (fun i => if i.val = 0 then some (796629664/1486760625) else if i.val = 1 then some (48556981/5947042500) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else paid)
def r316 : Rule 5 := row
  (fun i => if i.val = 0 then some (169037329/1486760625) else if i.val = 1 then some (83678978/297352125) else if i.val = 3 then some (4333189481/5352338250) else none)
  (fun i => if i.val = 0 then r254 else if i.val = 1 then r315 else if i.val = 3 then r7 else paid)
def r317 : Rule 5 := row
  (fun i => if i.val = 0 then some (927371509/2339820000) else if i.val = 1 then some (10327748099/21409353000) else if i.val = 2 then some (6592620971/107046765000) else if i.val = 3 then some (152452417801/171274824000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r314 else if i.val = 2 then r316 else if i.val = 3 then r54 else paid)
def r318 : Rule 5 := row
  (fun i => if i.val = 2 then some (8471087069/28545804000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r319 : Rule 5 := row
  (fun i => if i.val = 2 then some (11921526779/38061072000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r318 else paid)
def r320 : Rule 5 := row
  (fun i => if i.val = 2 then some (11921526779/38061072000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r319 else paid)
def r321 : Rule 5 := row
  (fun i => if i.val = 2 then some (11921526779/38061072000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r320 else paid)
def r322 : Rule 5 := row
  (fun i => if i.val = 0 then some (927371509/2339820000) else if i.val = 1 then some (10327748099/21409353000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (152452417801/171274824000) else none)
  (fun i => if i.val = 0 then r307 else if i.val = 1 then r312 else if i.val = 2 then r317 else if i.val = 3 then r321 else paid)
def r323 : Rule 5 := row
  (fun i => if i.val = 3 then some (717235337/12233916000) else none)
  (fun i => if i.val = 3 then r2 else paid)
def r324 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (11921526779/128456118000) else none)
  (fun i => if i.val = 2 then r323 else if i.val = 3 then r7 else paid)
def r325 : Rule 5 := row
  (fun i => if i.val = 2 then some (25741109/1403892000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r326 : Rule 5 := row
  (fun i => if i.val = 2 then some (11921526779/342549648000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r325 else paid)
def r327 : Rule 5 := row
  (fun i => if i.val = 2 then some (11921526779/342549648000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r326 else paid)
def r328 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (11921526779/128456118000) else none)
  (fun i => if i.val = 2 then r324 else if i.val = 3 then r327 else paid)
def r329 : Rule 5 := row
  (fun i => if i.val = 3 then some (717235337/8155944000) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r330 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (11921526779/114183216000) else none)
  (fun i => if i.val = 2 then r329 else if i.val = 3 then r2 else paid)
def r331 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (11921526779/114183216000) else none)
  (fun i => if i.val = 2 then r330 else if i.val = 3 then r2 else paid)
def r332 : Rule 5 := row
  (fun i => if i.val = 2 then some (8471087069/42818706000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r333 : Rule 5 := row
  (fun i => if i.val = 2 then some (11921526779/42818706000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r24 else if i.val = 3 then r332 else paid)
def r334 : Rule 5 := row
  (fun i => if i.val = 2 then some (11921526779/42818706000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r331 else if i.val = 3 then r333 else paid)
def r335 : Rule 5 := row
  (fun i => if i.val = 2 then some (11921526779/42818706000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r328 else if i.val = 3 then r334 else paid)
def r336 : Rule 5 := row
  (fun i => if i.val = 0 then some (927371509/2339820000) else if i.val = 1 then some (10327748099/21409353000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (152452417801/171274824000) else none)
  (fun i => if i.val = 0 then r300 else if i.val = 1 then r306 else if i.val = 2 then r322 else if i.val = 3 then r335 else paid)
def r337 : Rule 5 := row
  (fun i => if i.val = 0 then some (289674533/3964695000) else if i.val = 1 then some (22479439/396469500) else if i.val = 2 then some (14585979683/21409353000) else none)
  (fun i => if i.val = 0 then r258 else if i.val = 1 then r295 else if i.val = 2 then r336 else paid)
def r338 : Rule 5 := row
  (fun i => if i.val = 2 then some (1269004577/2114504000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r339 : Rule 5 := row
  (fun i => if i.val = 3 then some (2030226017/2114504000) else none)
  (fun i => if i.val = 3 then r2 else paid)
def r340 : Rule 5 := row
  (fun i => if i.val = 0 then some (817708939/2643130000) else none)
  (fun i => if i.val = 0 then r0 else paid)
def r341 : Rule 5 := row
  (fun i => if i.val = 0 then some (606258539/2643130000) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 3 then r340 else paid)
def r342 : Rule 5 := row
  (fun i => if i.val = 0 then some (817708939/2643130000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 3 then r340 else paid)
def r343 : Rule 5 := row
  (fun i => if i.val = 0 then some (394808139/2643130000) else if i.val = 1 then some (599008741/1321565000) else if i.val = 2 then some (4/25) else if i.val = 3 then some (2/5) else none)
  (fun i => if i.val = 0 then r339 else if i.val = 1 then r0 else if i.val = 2 then r341 else if i.val = 3 then r342 else paid)
def r344 : Rule 5 := row
  (fun i => if i.val = 0 then some (267937899/2643130000) else if i.val = 1 then some (535573621/1321565000) else if i.val = 2 then some (3/25) else none)
  (fun i => if i.val = 0 then r338 else if i.val = 1 then r0 else if i.val = 2 then r343 else paid)
def r345 : Rule 5 := row
  (fun i => if i.val = 2 then some (80955261/132156500) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r346 : Rule 5 := row
  (fun i => if i.val = 0 then some (86996701/566385000) else if i.val = 2 then some (93793349/142729020) else none)
  (fun i => if i.val = 0 then r345 else if i.val = 2 then r24 else paid)
def r347 : Rule 5 := row
  (fun i => if i.val = 2 then some (12802114237/23788170000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r348 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (12802114237/23788170000) else none)
  (fun i => if i.val = 0 then r347 else if i.val = 2 then r0 else paid)
def r349 : Rule 5 := row
  (fun i => if i.val = 2 then some (3988256231/5947042500) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r350 : Rule 5 := row
  (fun i => if i.val = 3 then some (369056431/594704250) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r351 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (369056431/594704250) else none)
  (fun i => if i.val = 2 then r350 else if i.val = 3 then r0 else paid)
def r352 : Rule 5 := row
  (fun i => if i.val = 2 then some (487997281/3964695000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r353 : Rule 5 := row
  (fun i => if i.val = 0 then some (1652938019/2643130000) else if i.val = 2 then some (250115581/3964695000) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r351 else if i.val = 3 then r352 else paid)
def r354 : Rule 5 := row
  (fun i => if i.val = 2 then some (1201642381/1784112750) else if i.val = 3 then some (225647819/2378817000) else none)
  (fun i => if i.val = 2 then r24 else if i.val = 3 then r7 else paid)
def r355 : Rule 5 := row
  (fun i => if i.val = 0 then some (986869259/2114504000) else if i.val = 1 then some (510199573/1585878000) else if i.val = 2 then some (1677405781/3964695000) else if i.val = 3 then some (2311756981/3171756000) else none)
  (fun i => if i.val = 0 then r348 else if i.val = 1 then r349 else if i.val = 2 then r353 else if i.val = 3 then r354 else paid)
def r356 : Rule 5 := row
  (fun i => if i.val = 0 then some (4792976459/15858780000) else if i.val = 1 then some (4847348719/23788170000) else if i.val = 2 then some (701411219/2378817000) else none)
  (fun i => if i.val = 0 then r344 else if i.val = 1 then r346 else if i.val = 2 then r355 else paid)
def r357 : Rule 5 := row
  (fun i => if i.val = 0 then some (288176933/566385000) else if i.val = 2 then some (19030501/84957750) else if i.val = 3 then some (69325559/101949300) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r6 else if i.val = 3 then r7 else paid)
def r358 : Rule 5 := row
  (fun i => if i.val = 0 then some (86996701/566385000) else if i.val = 2 then some (25147529/84957750) else none)
  (fun i => if i.val = 0 then r4 else if i.val = 2 then r357 else paid)
def r359 : Rule 5 := row
  (fun i => if i.val = 2 then some (469420133/1132770000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r360 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (3376560781/6796620000) else none)
  (fun i => if i.val = 0 then r359 else if i.val = 2 then r11 else paid)
def r361 : Rule 5 := row
  (fun i => if i.val = 0 then some (23561581/566385000) else if i.val = 3 then some (187888819/302072000) else none)
  (fun i => if i.val = 0 then r1 else if i.val = 3 then r2 else paid)
def r362 : Rule 5 := row
  (fun i => if i.val = 0 then some (320800499/679662000) else if i.val = 2 then some (168555791/4531080000) else if i.val = 3 then some (3224317123/4077972000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r361 else if i.val = 3 then r7 else paid)
def r363 : Rule 5 := row
  (fun i => if i.val = 0 then some (320800499/679662000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (3224317123/4077972000) else none)
  (fun i => if i.val = 0 then r360 else if i.val = 2 then r362 else if i.val = 3 then r7 else paid)
def r364 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (139557299/302072000) else none)
  (fun i => if i.val = 0 then r358 else if i.val = 2 then r363 else paid)
def r365 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r11 else if i.val = 2 then r122 else paid)
def r366 : Rule 5 := row
  (fun i => if i.val = 0 then some (16434830639/63435120000) else if i.val = 2 then some (6288233209/31717560000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r11 else paid)
def r367 : Rule 5 := row
  (fun i => if i.val = 0 then some (6288233209/31717560000) else if i.val = 2 then some (1286121407/7929390000) else if i.val = 3 then some (36822275323/38061072000) else none)
  (fun i => if i.val = 0 then r365 else if i.val = 2 then r366 else if i.val = 3 then r54 else paid)
def r368 : Rule 5 := row
  (fun i => if i.val = 2 then some (3531524347/9515268000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r369 : Rule 5 := row
  (fun i => if i.val = 0 then some (10848314501/31717560000) else none)
  (fun i => if i.val = 0 then r122 else paid)
def r370 : Rule 5 := row
  (fun i => if i.val = 0 then some (6288233209/31717560000) else if i.val = 2 then some (24151559081/63435120000) else if i.val = 3 then some (1140020323/2378817000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r11 else if i.val = 3 then r369 else paid)
def r371 : Rule 5 := row
  (fun i => if i.val = 3 then some (46216981/113277000) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r372 : Rule 5 := row
  (fun i => if i.val = 2 then some (114183181/1132770000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r373 : Rule 5 := row
  (fun i => if i.val = 2 then some (23561581/1132770000) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 2 then r371 else if i.val = 3 then r372 else paid)
def r374 : Rule 5 := row
  (fun i => if i.val = 2 then some (187888819/755180000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r375 : Rule 5 := row
  (fun i => if i.val = 2 then some (187888819/755180000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r374 else paid)
def r376 : Rule 5 := row
  (fun i => if i.val = 0 then some (23561581/566385000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (187888819/302072000) else none)
  (fun i => if i.val = 0 then r373 else if i.val = 2 then r361 else if i.val = 3 then r375 else paid)
def r377 : Rule 5 := row
  (fun i => if i.val = 0 then some (3198639953/7929390000) else if i.val = 1 then some (17103015863/47576340000) else if i.val = 2 then some (7277819611/31717560000) else if i.val = 3 then some (64048630787/76122144000) else none)
  (fun i => if i.val = 0 then r370 else if i.val = 1 then r0 else if i.val = 2 then r376 else if i.val = 3 then r54 else paid)
def r378 : Rule 5 := row
  (fun i => if i.val = 3 then some (102403703/6343512000) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r379 : Rule 5 := row
  (fun i => if i.val = 2 then some (102403703/12687024000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r380 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (102403703/6343512000) else none)
  (fun i => if i.val = 2 then r378 else if i.val = 3 then r379 else paid)
def r381 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (698692501/4893566400) else none)
  (fun i => if i.val = 2 then r380 else if i.val = 3 then r7 else paid)
def r382 : Rule 5 := row
  (fun i => if i.val = 3 then some (102403703/12687024000) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r383 : Rule 5 := row
  (fun i => if i.val = 2 then some (102403703/6343512000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r384 : Rule 5 := row
  (fun i => if i.val = 2 then some (102403703/6343512000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r382 else if i.val = 3 then r383 else paid)
def r385 : Rule 5 := row
  (fun i => if i.val = 2 then some (698692501/1631188800) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r24 else if i.val = 3 then r384 else paid)
def r386 : Rule 5 := row
  (fun i => if i.val = 2 then some (698692501/1631188800) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r381 else if i.val = 3 then r385 else paid)
def r387 : Rule 5 := row
  (fun i => if i.val = 0 then some (3198639953/7929390000) else if i.val = 1 then some (17103015863/47576340000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (64048630787/76122144000) else none)
  (fun i => if i.val = 0 then r367 else if i.val = 1 then r368 else if i.val = 2 then r377 else if i.val = 3 then r386 else paid)
def r388 : Rule 5 := row
  (fun i => if i.val = 0 then some (51880831/495586875) else if i.val = 1 then some (144088351/951526800) else if i.val = 2 then some (1099844257/2114504000) else none)
  (fun i => if i.val = 0 then r356 else if i.val = 1 then r364 else if i.val = 2 then r387 else paid)
def r389 : Rule 5 := row
  (fun i => if i.val = 1 then some (42758898229/71364510000) else if i.val = 2 then some (129502187/142729020000) else if i.val = 3 then some (21140461981/21409353000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r266 else if i.val = 3 then r0 else paid)
def r390 : Rule 5 := row
  (fun i => if i.val = 1 then some (42758898229/71364510000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (128187226981/128456118000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r389 else if i.val = 3 then r7 else paid)
def r391 : Rule 5 := row
  (fun i => if i.val = 2 then some (129502187/142729020000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r392 : Rule 5 := row
  (fun i => if i.val = 0 then some (1487594447/14272902000) else if i.val = 2 then some (1584601037/15292395000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r0 else paid)
def r393 : Rule 5 := row
  (fun i => if i.val = 0 then some (1487594447/14272902000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r391 else if i.val = 2 then r392 else paid)
def r394 : Rule 5 := row
  (fun i => if i.val = 0 then some (1030119809/142729020000) else if i.val = 1 then some (339757839527/570916080000) else if i.val = 2 then some (4615274887/23788170000) else if i.val = 3 then some (136294230907/137019859200) else none)
  (fun i => if i.val = 0 then r390 else if i.val = 1 then r26 else if i.val = 2 then r393 else if i.val = 3 then r54 else paid)
def r395 : Rule 5 := row
  (fun i => if i.val = 0 then some (29622386753/285458040000) else if i.val = 2 then some (1584601037/15292395000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r0 else paid)
def r396 : Rule 5 := row
  (fun i => if i.val = 0 then some (1584601037/15292395000) else if i.val = 2 then some (129502187/570916080000) else none)
  (fun i => if i.val = 0 then r11 else if i.val = 2 then r395 else paid)
def r397 : Rule 5 := row
  (fun i => if i.val = 0 then some (1584601037/15292395000) else if i.val = 2 then some (44498331223/428187060000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r0 else paid)
def r398 : Rule 5 := row
  (fun i => if i.val = 0 then some (129502187/285458040000) else if i.val = 2 then some (1584601037/15292395000) else none)
  (fun i => if i.val = 0 then r397 else if i.val = 2 then r122 else paid)
def r399 : Rule 5 := row
  (fun i => if i.val = 0 then some (129502187/285458040000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r396 else if i.val = 2 then r398 else paid)
def r400 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (339757839527/570916080000) else if i.val = 2 then some (4615274887/23788170000) else if i.val = 3 then some (136294230907/137019859200) else none)
  (fun i => if i.val = 0 then r394 else if i.val = 1 then r26 else if i.val = 2 then r399 else if i.val = 3 then r54 else paid)
def r401 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else none)
  (fun i => if i.val = 0 then r122 else paid)
def r402 : Rule 5 := row
  (fun i => if i.val = 0 then some (15154239133/23788170000) else if i.val = 3 then some (1513545757/1522442880) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 3 then r2 else paid)
def r403 : Rule 5 := row
  (fun i => if i.val = 0 then some (51388376737/71364510000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (3416599357/3425496480) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r402 else if i.val = 3 then r7 else paid)
def r404 : Rule 5 := row
  (fun i => if i.val = 0 then some (51388376737/71364510000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (3416599357/3425496480) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r403 else if i.val = 3 then r7 else paid)
def r405 : Rule 5 := row
  (fun i => if i.val = 1 then some (23955731789/190305360000) else if i.val = 2 then some (23955731789/190305360000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r406 : Rule 5 := row
  (fun i => if i.val = 1 then some (23955731789/190305360000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 1 then r11 else if i.val = 2 then r405 else paid)
def r407 : Rule 5 := row
  (fun i => if i.val = 0 then some (152814209903/214093530000) else if i.val = 1 then some (519755689/10194930000) else if i.val = 2 then some (42760876783/285458040000) else if i.val = 3 then some (220867424279/228366432000) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r404 else if i.val = 2 then r406 else if i.val = 3 then r54 else paid)
def r408 : Rule 5 := row
  (fun i => if i.val = 0 then some (28721769131/142729020000) else if i.val = 2 then some (2831355053/428187060000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r0 else paid)
def r409 : Rule 5 := row
  (fun i => if i.val = 0 then some (1030119809/142729020000) else if i.val = 1 then some (339757839527/570916080000) else if i.val = 2 then some (4615274887/15858780000) else if i.val = 3 then some (7838112907/8563741200) else none)
  (fun i => if i.val = 0 then r389 else if i.val = 1 then r26 else if i.val = 2 then r408 else if i.val = 3 then r0 else paid)
def r410 : Rule 5 := row
  (fun i => if i.val = 0 then some (2831355053/428187060000) else if i.val = 2 then some (44498331223/428187060000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r0 else paid)
def r411 : Rule 5 := row
  (fun i => if i.val = 0 then some (4166697617/28545804000) else if i.val = 2 then some (2831355053/428187060000) else none)
  (fun i => if i.val = 0 then r410 else if i.val = 2 then r122 else paid)
def r412 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (339757839527/570916080000) else if i.val = 2 then some (4615274887/15858780000) else if i.val = 3 then some (7838112907/8563741200) else none)
  (fun i => if i.val = 0 then r409 else if i.val = 1 then r26 else if i.val = 2 then r411 else if i.val = 3 then r0 else paid)
def r413 : Rule 5 := row
  (fun i => if i.val = 1 then some (2292561443/11418321600) else if i.val = 2 then some (519755689/10194930000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r414 : Rule 5 := row
  (fun i => if i.val = 0 then some (152814209903/214093530000) else if i.val = 1 then some (519755689/10194930000) else if i.val = 2 then some (42760876783/190305360000) else if i.val = 3 then some (220867424279/228366432000) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r403 else if i.val = 2 then r413 else if i.val = 3 then r54 else paid)
def r415 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 3 then some (295416169/297352125) else none)
  (fun i => if i.val = 0 then r266 else if i.val = 3 then r0 else paid)
def r416 : Rule 5 := row
  (fun i => if i.val = 0 then some (289905499/11894085000) else if i.val = 1 then some (14006227973/23788170000) else if i.val = 2 then some (5512429427/14272902000) else if i.val = 3 then some (296518303/356822550) else none)
  (fun i => if i.val = 0 then r415 else if i.val = 1 then r26 else if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r417 : Rule 5 := row
  (fun i => if i.val = 1 then some (30909558107/142729020000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r418 : Rule 5 := row
  (fun i => if i.val = 0 then some (7877659487/23788170000) else if i.val = 1 then some (519755689/10194930000) else if i.val = 2 then some (1853239127/5286260000) else if i.val = 3 then some (30562064279/38061072000) else none)
  (fun i => if i.val = 0 then r417 else if i.val = 1 then r402 else if i.val = 2 then r0 else if i.val = 3 then r2 else paid)
def r419 : Rule 5 := row
  (fun i => if i.val = 0 then some (4615274887/11894085000) else if i.val = 1 then some (794339557/7929390000) else if i.val = 3 then some (2057275217/2854580400) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r361 else if i.val = 3 then r7 else paid)
def r420 : Rule 5 := row
  (fun i => if i.val = 0 then some (638593999/1189408500) else if i.val = 1 then some (33228802099/95152680000) else if i.val = 2 then some (1680865433/14272902000) else if i.val = 3 then some (9381931109/11418321600) else none)
  (fun i => if i.val = 0 then r416 else if i.val = 1 then r418 else if i.val = 2 then r419 else if i.val = 3 then r54 else paid)
def r421 : Rule 5 := row
  (fun i => if i.val = 3 then some (32021369/356822550) else none)
  (fun i => if i.val = 3 then r2 else paid)
def r422 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (169915493/1141832160) else none)
  (fun i => if i.val = 2 then r421 else if i.val = 3 then r7 else paid)
def r423 : Rule 5 := row
  (fun i => if i.val = 3 then some (32021369/237881700) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r424 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (169915493/1014961920) else none)
  (fun i => if i.val = 2 then r423 else if i.val = 3 then r2 else paid)
def r425 : Rule 5 := row
  (fun i => if i.val = 2 then some (32021369/237881700) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r426 : Rule 5 := row
  (fun i => if i.val = 2 then some (169915493/507480960) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r11 else if i.val = 3 then r425 else paid)
def r427 : Rule 5 := row
  (fun i => if i.val = 2 then some (169915493/507480960) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r424 else if i.val = 3 then r426 else paid)
def r428 : Rule 5 := row
  (fun i => if i.val = 2 then some (169915493/507480960) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r422 else if i.val = 3 then r427 else paid)
def r429 : Rule 5 := row
  (fun i => if i.val = 0 then some (23711057599/42818706000) else if i.val = 1 then some (33228802099/95152680000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (9381931109/11418321600) else none)
  (fun i => if i.val = 0 then r412 else if i.val = 1 then r414 else if i.val = 2 then r420 else if i.val = 3 then r428 else paid)
def r430 : Rule 5 := row
  (fun i => if i.val = 2 then some (1524048587/22836643200) else if i.val = 3 then some (1524048587/22836643200) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r431 : Rule 5 := row
  (fun i => if i.val = 2 then some (1524048587/22836643200) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r2 else if i.val = 3 then r430 else paid)
def r432 : Rule 5 := row
  (fun i => if i.val = 2 then some (337235561/7612214400) else if i.val = 3 then some (32021369/713645100) else none)
  (fun i => if i.val = 2 then r7 else if i.val = 3 then r431 else paid)
def r433 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (1524048587/22836643200) else none)
  (fun i => if i.val = 2 then r430 else if i.val = 3 then r11 else paid)
def r434 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r431 else if i.val = 3 then r433 else paid)
def r435 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (32021369/713645100) else none)
  (fun i => if i.val = 2 then r432 else if i.val = 3 then r434 else paid)
def r436 : Rule 5 := row
  (fun i => if i.val = 2 then some (2036390491/22836643200) else if i.val = 3 then some (337235561/7612214400) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r437 : Rule 5 := row
  (fun i => if i.val = 2 then some (337235561/7612214400) else if i.val = 3 then some (32021369/475763400) else none)
  (fun i => if i.val = 2 then r2 else if i.val = 3 then r436 else paid)
def r438 : Rule 5 := row
  (fun i => if i.val = 2 then some (337235561/7612214400) else if i.val = 3 then some (1524048587/22836643200) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r439 : Rule 5 := row
  (fun i => if i.val = 2 then some (32021369/951526800) else if i.val = 3 then some (337235561/7612214400) else none)
  (fun i => if i.val = 2 then r438 else if i.val = 3 then r11 else paid)
def r440 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (32021369/475763400) else none)
  (fun i => if i.val = 2 then r437 else if i.val = 3 then r439 else paid)
def r441 : Rule 5 := row
  (fun i => if i.val = 2 then some (337235561/7612214400) else if i.val = 3 then some (3061074299/22836643200) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r442 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (3061074299/22836643200) else none)
  (fun i => if i.val = 2 then r441 else if i.val = 3 then r0 else paid)
def r443 : Rule 5 := row
  (fun i => if i.val = 2 then some (32021369/356822550) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r444 : Rule 5 := row
  (fun i => if i.val = 2 then some (3061074299/11418321600) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r442 else if i.val = 3 then r443 else paid)
def r445 : Rule 5 := row
  (fun i => if i.val = 2 then some (3061074299/11418321600) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r440 else if i.val = 3 then r444 else paid)
def r446 : Rule 5 := row
  (fun i => if i.val = 2 then some (3061074299/11418321600) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r435 else if i.val = 3 then r445 else paid)
def r447 : Rule 5 := row
  (fun i => if i.val = 0 then some (23711057599/42818706000) else if i.val = 1 then some (33228802099/95152680000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (9381931109/11418321600) else none)
  (fun i => if i.val = 0 then r400 else if i.val = 1 then r407 else if i.val = 2 then r429 else if i.val = 3 then r446 else paid)
def r448 : Rule 5 := row
  (fun i => if i.val = 0 then some (7908791/37759000) else if i.val = 1 then some (748122401/7929390000) else if i.val = 2 then some (3416599357/5709160800) else none)
  (fun i => if i.val = 0 then r295 else if i.val = 1 then r388 else if i.val = 2 then r447 else paid)
def r449 : Rule 5 := row
  (fun i => if i.val = 1 then some (1005873091/7929390000) else if i.val = 3 then some (158180889/169160320) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 3 then r2 else paid)
def r450 : Rule 5 := row
  (fun i => if i.val = 1 then some (3811935433/7929390000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (369631289/380610720) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r449 else if i.val = 3 then r7 else paid)
def r451 : Rule 5 := row
  (fun i => if i.val = 1 then some (3811935433/7929390000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (369631289/380610720) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 2 then r450 else if i.val = 3 then r7 else paid)
def r452 : Rule 5 := row
  (fun i => if i.val = 0 then some (4140599557/31717560000) else if i.val = 1 then some (4454336819/15858780000) else if i.val = 2 then some (4140599557/31717560000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r453 : Rule 5 := row
  (fun i => if i.val = 0 then some (4140599557/31717560000) else if i.val = 1 then some (29297934161/47576340000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r11 else if i.val = 1 then r68 else if i.val = 2 then r452 else paid)
def r454 : Rule 5 := row
  (fun i => if i.val = 0 then some (1663201339/31717560000) else if i.val = 1 then some (26820535943/47576340000) else if i.val = 2 then some (412899703/2643130000) else if i.val = 3 then some (16178641037/16916032000) else none)
  (fun i => if i.val = 0 then r451 else if i.val = 1 then r68 else if i.val = 2 then r453 else if i.val = 3 then r54 else paid)
def r455 : Rule 5 := row
  (fun i => if i.val = 0 then some (497610187/2265540000) else none)
  (fun i => if i.val = 0 then r0 else paid)
def r456 : Rule 5 := row
  (fun i => if i.val = 0 then some (795253499/3171756000) else if i.val = 1 then some (0/1) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r455 else paid)
def r457 : Rule 5 := row
  (fun i => if i.val = 0 then some (795253499/3171756000) else if i.val = 1 then some (0/1) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r456 else paid)
def r458 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (29297934161/47576340000) else if i.val = 2 then some (4140599557/31717560000) else none)
  (fun i => if i.val = 0 then r452 else if i.val = 1 then r68 else if i.val = 2 then r122 else paid)
def r459 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (29297934161/47576340000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r453 else if i.val = 1 then r68 else if i.val = 2 then r458 else paid)
def r460 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (26820535943/47576340000) else if i.val = 2 then some (412899703/2643130000) else if i.val = 3 then some (16178641037/16916032000) else none)
  (fun i => if i.val = 0 then r454 else if i.val = 1 then r457 else if i.val = 2 then r459 else if i.val = 3 then r54 else paid)
def r461 : Rule 5 := row
  (fun i => if i.val = 1 then some (10915465963/31717560000) else if i.val = 2 then some (497610187/1699155000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r11 else paid)
def r462 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (2380291667/6343512000) else if i.val = 2 then some (26820535943/71364510000) else none)
  (fun i => if i.val = 0 then r461 else if i.val = 1 then r26 else if i.val = 2 then r24 else paid)
def r463 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (2380291667/6343512000) else if i.val = 2 then some (26820535943/71364510000) else none)
  (fun i => if i.val = 0 then r462 else if i.val = 1 then r26 else if i.val = 2 then r24 else paid)
def r464 : Rule 5 := row
  (fun i => if i.val = 2 then some (551313631/2643130000) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r465 : Rule 5 := row
  (fun i => if i.val = 0 then some (551313631/5286260000) else none)
  (fun i => if i.val = 0 then r0 else paid)
def r466 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (551313631/2643130000) else none)
  (fun i => if i.val = 0 then r464 else if i.val = 2 then r465 else paid)
def r467 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 2 then some (28125931993/71364510000) else none)
  (fun i => if i.val = 0 then r466 else if i.val = 2 then r24 else paid)
def r468 : Rule 5 := row
  (fun i => if i.val = 0 then some (4302098411/7929390000) else if i.val = 3 then some (158180889/169160320) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 3 then r2 else paid)
def r469 : Rule 5 := row
  (fun i => if i.val = 0 then some (1820016031/2643130000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (369631289/380610720) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r468 else if i.val = 3 then r7 else paid)
def r470 : Rule 5 := row
  (fun i => if i.val = 0 then some (1820016031/2643130000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (369631289/380610720) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 2 then r469 else if i.val = 3 then r7 else paid)
def r471 : Rule 5 := row
  (fun i => if i.val = 1 then some (9815126843/31717560000) else if i.val = 2 then some (256728089/1039920000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else paid)
def r472 : Rule 5 := row
  (fun i => if i.val = 1 then some (7277722043/31717560000) else if i.val = 2 then some (173534489/1039920000) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else if i.val = 3 then r471 else paid)
def r473 : Rule 5 := row
  (fun i => if i.val = 0 then some (23561581/566385000) else if i.val = 1 then some (264719911/1268702400) else if i.val = 2 then some (3088718431/21145040000) else if i.val = 3 then some (187888819/302072000) else none)
  (fun i => if i.val = 0 then r472 else if i.val = 1 then r0 else if i.val = 2 then r0 else if i.val = 3 then r2 else paid)
def r474 : Rule 5 := row
  (fun i => if i.val = 0 then some (60886220551/95152680000) else if i.val = 1 then some (3088718431/21145040000) else if i.val = 2 then some (3969840257/42290080000) else if i.val = 3 then some (91132093607/101496192000) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r469 else if i.val = 2 then r473 else if i.val = 3 then r54 else paid)
def r475 : Rule 5 := row
  (fun i => if i.val = 0 then some (60886220551/95152680000) else if i.val = 1 then some (3088718431/21145040000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (91132093607/101496192000) else none)
  (fun i => if i.val = 0 then r467 else if i.val = 1 then r470 else if i.val = 2 then r474 else if i.val = 3 then r54 else paid)
def r476 : Rule 5 := row
  (fun i => if i.val = 1 then some (10915465963/31717560000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r477 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (2380291667/6343512000) else none)
  (fun i => if i.val = 0 then r476 else if i.val = 1 then r26 else paid)
def r478 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (2380291667/6343512000) else none)
  (fun i => if i.val = 0 then r477 else if i.val = 1 then r26 else paid)
def r479 : Rule 5 := row
  (fun i => if i.val = 1 then some (971658793/4531080000) else if i.val = 2 then some (1380599189/5286260000) else if i.val = 3 then some (1323048691/1585878000) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r480 : Rule 5 := row
  (fun i => if i.val = 0 then some (4337067809/31717560000) else if i.val = 1 then some (3088718431/21145040000) else if i.val = 2 then some (12230122459/63435120000) else if i.val = 3 then some (2305529391/3383206400) else none)
  (fun i => if i.val = 0 then r479 else if i.val = 1 then r0 else if i.val = 2 then r0 else if i.val = 3 then r2 else paid)
def r481 : Rule 5 := row
  (fun i => if i.val = 0 then some (2324363219/3171756000) else none)
  (fun i => if i.val = 0 then r0 else paid)
def r482 : Rule 5 := row
  (fun i => if i.val = 0 then some (11925969277/15858780000) else if i.val = 1 then some (0/1) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r481 else paid)
def r483 : Rule 5 := row
  (fun i => if i.val = 0 then some (2995141273/4531080000) else if i.val = 1 then some (1481983583/21145040000) else if i.val = 2 then some (3088718431/21145040000) else if i.val = 3 then some (13306262827/14499456000) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r480 else if i.val = 2 then r482 else if i.val = 3 then r54 else paid)
def r484 : Rule 5 := row
  (fun i => if i.val = 0 then some (59580824501/95152680000) else if i.val = 1 then some (3729703/120828800) else if i.val = 2 then some (414642779/5286260000) else if i.val = 3 then some (29942232519/33832064000) else none)
  (fun i => if i.val = 0 then r478 else if i.val = 1 then r474 else if i.val = 2 then r483 else if i.val = 3 then r54 else paid)
def r485 : Rule 5 := row
  (fun i => if i.val = 2 then some (9508098437/25374048000) else none)
  (fun i => if i.val = 2 then r11 else paid)
def r486 : Rule 5 := row
  (fun i => if i.val = 2 then some (30685691317/76122144000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r24 else if i.val = 3 then r485 else paid)
def r487 : Rule 5 := row
  (fun i => if i.val = 2 then some (30685691317/76122144000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r24 else if i.val = 3 then r486 else paid)
def r488 : Rule 5 := row
  (fun i => if i.val = 2 then some (30685691317/76122144000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r24 else if i.val = 3 then r487 else paid)
def r489 : Rule 5 := row
  (fun i => if i.val = 0 then some (59580824501/95152680000) else if i.val = 1 then some (3729703/120828800) else if i.val = 2 then some (0/1) else if i.val = 3 then some (29942232519/33832064000) else none)
  (fun i => if i.val = 0 then r463 else if i.val = 1 then r475 else if i.val = 2 then r484 else if i.val = 3 then r488 else paid)
def r490 : Rule 5 := row
  (fun i => if i.val = 0 then some (264719911/1268702400) else if i.val = 2 then some (1663201339/31717560000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r0 else paid)
def r491 : Rule 5 := row
  (fun i => if i.val = 0 then some (1663201339/31717560000) else if i.val = 1 then some (26820535943/47576340000) else if i.val = 2 then some (1238699109/5286260000) else if i.val = 3 then some (16178641037/16916032000) else none)
  (fun i => if i.val = 0 then r450 else if i.val = 1 then r68 else if i.val = 2 then r490 else if i.val = 3 then r54 else paid)
def r492 : Rule 5 := row
  (fun i => if i.val = 0 then some (1663201339/31717560000) else if i.val = 2 then some (4140599557/31717560000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 2 then r0 else paid)
def r493 : Rule 5 := row
  (fun i => if i.val = 0 then some (1238699109/10572520000) else if i.val = 2 then some (1663201339/31717560000) else none)
  (fun i => if i.val = 0 then r492 else if i.val = 2 then r122 else paid)
def r494 : Rule 5 := row
  (fun i => if i.val = 0 then some (0/1) else if i.val = 1 then some (26820535943/47576340000) else if i.val = 2 then some (1238699109/5286260000) else if i.val = 3 then some (16178641037/16916032000) else none)
  (fun i => if i.val = 0 then r491 else if i.val = 1 then r457 else if i.val = 2 then r493 else if i.val = 3 then r54 else paid)
def r495 : Rule 5 := row
  (fun i => if i.val = 3 then some (52455689/63435120) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r496 : Rule 5 := row
  (fun i => if i.val = 0 then some (1005873091/47576340000) else if i.val = 2 then some (9424060117/23788170000) else if i.val = 3 then some (183018974/297352125) else none)
  (fun i => if i.val = 0 then r495 else if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r497 : Rule 5 := row
  (fun i => if i.val = 0 then some (1005873091/47576340000) else if i.val = 1 then some (0/1) else if i.val = 2 then some (9424060117/23788170000) else if i.val = 3 then some (678605849/792939000) else none)
  (fun i => if i.val = 0 then r449 else if i.val = 1 then r496 else if i.val = 2 then r0 else if i.val = 3 then r2 else paid)
def r498 : Rule 5 := row
  (fun i => if i.val = 0 then some (3480166987/11894085000) else if i.val = 1 then some (82166031/1321565000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r26 else paid)
def r499 : Rule 5 := row
  (fun i => if i.val = 0 then some (595571567/6343512000) else if i.val = 1 then some (34797905509/71364510000) else if i.val = 2 then some (15870262399/47576340000) else if i.val = 3 then some (71314955749/76122144000) else none)
  (fun i => if i.val = 0 then r497 else if i.val = 1 then r498 else if i.val = 2 then r0 else if i.val = 3 then r54 else paid)
def r500 : Rule 5 := row
  (fun i => if i.val = 0 then some (82166031/1321565000) else if i.val = 1 then some (633915431/1321565000) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r26 else paid)
def r501 : Rule 5 := row
  (fun i => if i.val = 1 then some (974214431/5286260000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r502 : Rule 5 := row
  (fun i => if i.val = 1 then some (551313631/5286260000) else if i.val = 2 then some (112475623/317175600) else if i.val = 3 then some (1/5) else none)
  (fun i => if i.val = 1 then r0 else if i.val = 2 then r0 else if i.val = 3 then r501 else paid)
def r503 : Rule 5 := row
  (fun i => if i.val = 0 then some (23561581/566385000) else if i.val = 1 then some (2139061/25620000) else if i.val = 2 then some (220579959/660782500) else if i.val = 3 then some (187888819/302072000) else none)
  (fun i => if i.val = 0 then r502 else if i.val = 1 then r468 else if i.val = 2 then r0 else if i.val = 3 then r2 else paid)
def r504 : Rule 5 := row
  (fun i => if i.val = 0 then some (1201837517/1982347500) else if i.val = 1 then some (414642779/2643130000) else if i.val = 3 then some (42940421/47576340) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r0 else if i.val = 3 then r7 else paid)
def r505 : Rule 5 := row
  (fun i => if i.val = 0 then some (839205971/1585878000) else if i.val = 1 then some (2311269141/10572520000) else if i.val = 2 then some (7953733/42290080) else if i.val = 3 then some (858568573/1014961920) else none)
  (fun i => if i.val = 0 then r500 else if i.val = 1 then r503 else if i.val = 2 then r504 else if i.val = 3 then r54 else paid)
def r506 : Rule 5 := row
  (fun i => if i.val = 0 then some (12747047/396469500) else if i.val = 1 then some (1176271181/2973521250) else if i.val = 3 then some (803022182/892056375) else none)
  (fun i => if i.val = 0 then r254 else if i.val = 1 then r26 else if i.val = 3 then r7 else paid)
def r507 : Rule 5 := row
  (fun i => if i.val = 0 then some (12747047/396469500) else if i.val = 1 then some (1176271181/1982347500) else if i.val = 3 then some (119283739/297352125) else none)
  (fun i => if i.val = 0 then r252 else if i.val = 1 then r0 else if i.val = 3 then r0 else paid)
def r508 : Rule 5 := row
  (fun i => if i.val = 0 then some (3461156387/11894085000) else if i.val = 1 then some (414642779/2643130000) else if i.val = 3 then some (125162647/190305360) else none)
  (fun i => if i.val = 0 then r507 else if i.val = 1 then r361 else if i.val = 3 then r7 else paid)
def r509 : Rule 5 := row
  (fun i => if i.val = 1 then some (2287094083/3964695000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r510 : Rule 5 := row
  (fun i => if i.val = 1 then some (7502060687/11894085000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 3 then r509 else paid)
def r511 : Rule 5 := row
  (fun i => if i.val = 1 then some (7502060687/11894085000) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 1 then r26 else if i.val = 3 then r510 else paid)
def r512 : Rule 5 := row
  (fun i => if i.val = 0 then some (3461156387/11894085000) else if i.val = 1 then some (0/1) else if i.val = 3 then some (125162647/190305360) else none)
  (fun i => if i.val = 0 then r506 else if i.val = 1 then r508 else if i.val = 3 then r511 else paid)
def r513 : Rule 5 := row
  (fun i => if i.val = 3 then some (114333151/991173750) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r514 : Rule 5 := row
  (fun i => if i.val = 0 then some (91527781/141596250) else if i.val = 1 then some (114333151/495586875) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else paid)
def r515 : Rule 5 := row
  (fun i => if i.val = 0 then some (91527781/141596250) else if i.val = 1 then some (114333151/495586875) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r513 else if i.val = 3 then r514 else paid)
def r516 : Rule 5 := row
  (fun i => if i.val = 0 then some (318081781/424788750) else if i.val = 1 then some (907272151/1486760625) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r68 else if i.val = 3 then r515 else paid)
def r517 : Rule 5 := row
  (fun i => if i.val = 0 then some (318081781/424788750) else if i.val = 1 then some (907272151/1486760625) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r68 else if i.val = 3 then r516 else paid)
def r518 : Rule 5 := row
  (fun i => if i.val = 0 then some (10417240549/23788170000) else if i.val = 1 then some (46599037/317175600) else if i.val = 2 then some (36353479/317175600) else if i.val = 3 then some (4/5) else none)
  (fun i => if i.val = 0 then r499 else if i.val = 1 then r505 else if i.val = 2 then r512 else if i.val = 3 then r517 else paid)
def r519 : Rule 5 := row
  (fun i => if i.val = 3 then some (10979431/317175600) else none)
  (fun i => if i.val = 3 then r2 else paid)
def r520 : Rule 5 := row
  (fun i => if i.val = 3 then some (10979431/211450400) else none)
  (fun i => if i.val = 3 then r0 else paid)
def r521 : Rule 5 := row
  (fun i => if i.val = 2 then some (53269511/845801600) else if i.val = 3 then some (14394617/507480960) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r522 : Rule 5 := row
  (fun i => if i.val = 2 then some (53269511/845801600) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r520 else if i.val = 3 then r521 else paid)
def r523 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (53269511/422900800) else none)
  (fun i => if i.val = 2 then r519 else if i.val = 3 then r522 else paid)
def r524 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (137849671/845801600) else none)
  (fun i => if i.val = 2 then r520 else if i.val = 3 then r2 else paid)
def r525 : Rule 5 := row
  (fun i => if i.val = 1 then some (248303219/566385000) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r526 : Rule 5 := row
  (fun i => if i.val = 0 then some (204804781/283192500) else if i.val = 1 then some (510802651/991173750) else if i.val = 2 then some (10979431/211450400) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r26 else if i.val = 2 then r525 else paid)
def r527 : Rule 5 := row
  (fun i => if i.val = 0 then some (318081781/424788750) else if i.val = 1 then some (907272151/1486760625) else if i.val = 2 then some (137849671/422900800) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r68 else if i.val = 2 then r11 else if i.val = 3 then r526 else paid)
def r528 : Rule 5 := row
  (fun i => if i.val = 0 then some (318081781/424788750) else if i.val = 1 then some (907272151/1486760625) else if i.val = 2 then some (137849671/422900800) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r68 else if i.val = 2 then r524 else if i.val = 3 then r527 else paid)
def r529 : Rule 5 := row
  (fun i => if i.val = 0 then some (318081781/424788750) else if i.val = 1 then some (907272151/1486760625) else if i.val = 2 then some (137849671/422900800) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r68 else if i.val = 2 then r523 else if i.val = 3 then r528 else paid)
def r530 : Rule 5 := row
  (fun i => if i.val = 0 then some (2645815437/5286260000) else if i.val = 1 then some (2876581319/10572520000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (4/5) else none)
  (fun i => if i.val = 0 then r494 else if i.val = 1 then r484 else if i.val = 2 then r518 else if i.val = 3 then r529 else paid)
def r531 : Rule 5 := row
  (fun i => if i.val = 2 then some (115890809/1268702400) else if i.val = 3 then some (115890809/1268702400) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r532 : Rule 5 := row
  (fun i => if i.val = 2 then some (115890809/1268702400) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r2 else if i.val = 3 then r531 else paid)
def r533 : Rule 5 := row
  (fun i => if i.val = 2 then some (52455689/634351200) else if i.val = 3 then some (10979431/634351200) else none)
  (fun i => if i.val = 2 then r7 else if i.val = 3 then r532 else paid)
def r534 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (115890809/1268702400) else none)
  (fun i => if i.val = 2 then r531 else if i.val = 3 then r11 else paid)
def r535 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 2 then r532 else if i.val = 3 then r534 else paid)
def r536 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (10979431/634351200) else none)
  (fun i => if i.val = 2 then r533 else if i.val = 3 then r535 else paid)
def r537 : Rule 5 := row
  (fun i => if i.val = 2 then some (1/10) else if i.val = 3 then some (52455689/634351200) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r538 : Rule 5 := row
  (fun i => if i.val = 2 then some (52455689/634351200) else if i.val = 3 then some (10979431/422900800) else none)
  (fun i => if i.val = 2 then r2 else if i.val = 3 then r537 else paid)
def r539 : Rule 5 := row
  (fun i => if i.val = 2 then some (52455689/634351200) else if i.val = 3 then some (115890809/1268702400) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r540 : Rule 5 := row
  (fun i => if i.val = 2 then some (10979431/845801600) else if i.val = 3 then some (52455689/634351200) else none)
  (fun i => if i.val = 2 then r539 else if i.val = 3 then r11 else paid)
def r541 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (10979431/422900800) else none)
  (fun i => if i.val = 2 then r538 else if i.val = 3 then r540 else paid)
def r542 : Rule 5 := row
  (fun i => if i.val = 2 then some (52455689/634351200) else if i.val = 3 then some (74414551/634351200) else none)
  (fun i => if i.val = 2 then r0 else if i.val = 3 then r0 else paid)
def r543 : Rule 5 := row
  (fun i => if i.val = 2 then some (10979431/211450400) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r544 : Rule 5 := row
  (fun i => if i.val = 2 then some (0/1) else if i.val = 3 then some (74414551/634351200) else none)
  (fun i => if i.val = 2 then r542 else if i.val = 3 then r543 else paid)
def r545 : Rule 5 := row
  (fun i => if i.val = 0 then some (5949013061/7929390000) else if i.val = 1 then some (2652787741/7929390000) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else paid)
def r546 : Rule 5 := row
  (fun i => if i.val = 0 then some (6009019643/7929390000) else if i.val = 1 then some (1453635661/2643130000) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r26 else if i.val = 2 then r545 else paid)
def r547 : Rule 5 := row
  (fun i => if i.val = 0 then some (204804781/283192500) else if i.val = 1 then some (510802651/991173750) else if i.val = 2 then some (10979431/317175600) else none)
  (fun i => if i.val = 0 then r122 else if i.val = 1 then r26 else if i.val = 2 then r546 else paid)
def r548 : Rule 5 := row
  (fun i => if i.val = 0 then some (318081781/424788750) else if i.val = 1 then some (907272151/1486760625) else if i.val = 2 then some (74414551/317175600) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r68 else if i.val = 2 then r544 else if i.val = 3 then r547 else paid)
def r549 : Rule 5 := row
  (fun i => if i.val = 0 then some (318081781/424788750) else if i.val = 1 then some (907272151/1486760625) else if i.val = 2 then some (74414551/317175600) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r68 else if i.val = 2 then r541 else if i.val = 3 then r548 else paid)
def r550 : Rule 5 := row
  (fun i => if i.val = 0 then some (318081781/424788750) else if i.val = 1 then some (907272151/1486760625) else if i.val = 2 then some (74414551/317175600) else if i.val = 3 then some (0/1) else none)
  (fun i => if i.val = 0 then r401 else if i.val = 1 then r68 else if i.val = 2 then r536 else if i.val = 3 then r549 else paid)
def r551 : Rule 5 := row
  (fun i => if i.val = 0 then some (2645815437/5286260000) else if i.val = 1 then some (2876581319/10572520000) else if i.val = 2 then some (0/1) else if i.val = 3 then some (4/5) else none)
  (fun i => if i.val = 0 then r460 else if i.val = 1 then r489 else if i.val = 2 then r530 else if i.val = 3 then r550 else paid)
def r552 : Rule 5 := row
  (fun i => if i.val = 0 then some (7908791/37759000) else if i.val = 1 then some (22479439/396469500) else if i.val = 2 then some (369631289/634351200) else none)
  (fun i => if i.val = 0 then r337 else if i.val = 1 then r448 else if i.val = 2 then r551 else paid)
def r553 : Rule 5 := row
  (fun i => if i.val = 0 then some (1715777639/19823475000) else if i.val = 1 then some (678605849/1982347500) else none)
  (fun i => if i.val = 0 then r222 else if i.val = 1 then r552 else paid)
def r554 : Rule 5 := row
  (fun i => if i.val = 0 then some (135026219/566385000) else none)
  (fun i => if i.val = 0 then r553 else paid)

def rule := r554
def g : Q := 46996167149/79293900000

end Simes.K5
