module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram1849_run : box27686_21_gram1829_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1829_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1829_right

private def box27686_21_gram1849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1829_right 0 0 1 7 (-39435493881426) false).map Grid.toRows)
private def box27686_21_gram1849_left : Option (Grid 12) := box27686_21_gram1849_leftRows.map Grid.ofRows
private theorem box27686_21_gram1849_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1829_right 0 0 1 7 (-39435493881426) false = box27686_21_gram1849_left := by decide +kernel

private def box27686_21_gram1849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1829_right 0 0 1 7 (-39435493881426) true).map Grid.toRows)
private def box27686_21_gram1849_right : Option (Grid 12) := box27686_21_gram1849_rightRows.map Grid.ofRows
private theorem box27686_21_gram1849_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1829_right 0 0 1 7 (-39435493881426) true = box27686_21_gram1849_right := by decide +kernel

private def box27686_21_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1849_left.bind (run row27686Orientation.signs 18 0xa0515031213032105371a271923021303210a2732173504375a1a4715471a37143713271))).map Grid.toRows)
private def box27686_21_gram1850_run0 : Option (Grid 12) := box27686_21_gram1850_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1850_run0_eq : (box27686_21_gram1849_left.bind (run row27686Orientation.signs 18 0xa0515031213032105371a271923021303210a2732173504375a1a4715471a37143713271)) = box27686_21_gram1850_run0 := by decide +kernel

private theorem box27686_21_gram1850_run : box27686_21_gram1849_left.bind (run row27686Orientation.signs 18 0xa0515031213032105371a271923021303210a2732173504375a1a4715471a37143713271) = box27686_21_gram1850_run0 :=
  box27686_21_gram1850_run0_eq

private def box27686_21_gram1850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1850_run0 0 0 3 7 (124793525984646) false).map Grid.toRows)
private def box27686_21_gram1850_left : Option (Grid 12) := box27686_21_gram1850_leftRows.map Grid.ofRows
private theorem box27686_21_gram1850_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1850_run0 0 0 3 7 (124793525984646) false = box27686_21_gram1850_left := by decide +kernel

private def box27686_21_gram1850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1850_run0 0 0 3 7 (124793525984646) true).map Grid.toRows)
private def box27686_21_gram1850_right : Option (Grid 12) := box27686_21_gram1850_rightRows.map Grid.ofRows
private theorem box27686_21_gram1850_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1850_run0 0 0 3 7 (124793525984646) true = box27686_21_gram1850_right := by decide +kernel

private def box27686_21_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1850_left.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_21_gram1851_run0 : Option (Grid 12) := box27686_21_gram1851_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1851_run0_eq : (box27686_21_gram1850_left.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_21_gram1851_run0 := by decide +kernel

private theorem box27686_21_gram1851_run : box27686_21_gram1850_left.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_21_gram1851_run0 :=
  box27686_21_gram1851_run0_eq

private def box27686_21_gram1851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1851_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1851_left : Option (Grid 12) := box27686_21_gram1851_leftRows.map Grid.ofRows
private theorem box27686_21_gram1851_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1851_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1851_left := by decide +kernel

private def box27686_21_gram1851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1851_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1851_right : Option (Grid 12) := box27686_21_gram1851_rightRows.map Grid.ofRows
private theorem box27686_21_gram1851_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1851_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1851_right := by decide +kernel

private def box27686_21_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1851_left.bind (run row27686Orientation.signs 19 0xb1838173b793978387a1b398984084a08490403184a043a78173a073807387a175a1a471a051))).map Grid.toRows)
private def box27686_21_gram1852_run0 : Option (Grid 12) := box27686_21_gram1852_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1852_run0_eq : (box27686_21_gram1851_left.bind (run row27686Orientation.signs 19 0xb1838173b793978387a1b398984084a08490403184a043a78173a073807387a175a1a471a051)) = box27686_21_gram1852_run0 := by decide +kernel

private theorem box27686_21_gram1852_run : box27686_21_gram1851_left.bind (run row27686Orientation.signs 19 0xb1838173b793978387a1b398984084a08490403184a043a78173a073807387a175a1a471a051) = box27686_21_gram1852_run0 :=
  box27686_21_gram1852_run0_eq

private def box27686_21_gram1852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1852_run0 0 0 1 7 (-46677939725959) false).map Grid.toRows)
private def box27686_21_gram1852_left : Option (Grid 12) := box27686_21_gram1852_leftRows.map Grid.ofRows
private theorem box27686_21_gram1852_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1852_run0 0 0 1 7 (-46677939725959) false = box27686_21_gram1852_left := by decide +kernel

private def box27686_21_gram1852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1852_run0 0 0 1 7 (-46677939725959) true).map Grid.toRows)
private def box27686_21_gram1852_right : Option (Grid 12) := box27686_21_gram1852_rightRows.map Grid.ofRows
private theorem box27686_21_gram1852_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1852_run0 0 0 1 7 (-46677939725959) true = box27686_21_gram1852_right := by decide +kernel

private def box27686_21_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1852_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2818271873176212130b597b19791748193978391838173b7927692615287a152a1b781957152719741923192a082a0a98032702130b197a974917497839183917381738073904387a175a1b7814371a2713271a0717051973187317031))).map Grid.toRows)
private def box27686_21_gram1853_run0 : Option (Grid 12) := box27686_21_gram1853_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1853_run0_eq : (box27686_21_gram1852_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2818271873176212130b597b19791748193978391838173b7927692615287a152a1b781957152719741923192a082a0a98032702130b197a974917497839183917381738073904387a175a1b7814371a2713271a0717051973187317031)) = box27686_21_gram1853_run0 := by decide +kernel

private def box27686_21_gram1853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1853_run0.bind (run row27686Orientation.signs 19 0x21b66175b265b562b2818271873176212130b597b19791748193978391838173b79276926152))).map Grid.toRows)
private def box27686_21_gram1853_run32 : Option (Grid 12) := box27686_21_gram1853_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1853_run32_eq : (box27686_21_gram1853_run0.bind (run row27686Orientation.signs 19 0x21b66175b265b562b2818271873176212130b597b19791748193978391838173b79276926152)) = box27686_21_gram1853_run32 := by decide +kernel

private theorem box27686_21_gram1853_run : box27686_21_gram1852_left.bind (run row27686Orientation.signs 51 0x21b66175b265b562b2818271873176212130b597b19791748193978391838173b7927692615287a152a1b781957152719741923192a082a0a98032702130b197a974917497839183917381738073904387a175a1b7814371a2713271a0717051973187317031) = box27686_21_gram1853_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x21b66175b265b562b2818271873176212130b597b19791748193978391838173b7927692615287a152a1b781957152719741923192a082a0a98032702130b197a974917497839183917381738073904387a175a1b7814371a2713271a0717051973187317031 box27686_21_gram1853_run0_eq (box27686_21_gram1853_run32_eq)

def box27686_21_gram1853 : Tree 12 := .close 51 0x21b66175b265b562b2818271873176212130b597b19791748193978391838173b7927692615287a152a1b781957152719741923192a082a0a98032702130b197a974917497839183917381738073904387a175a1b7814371a2713271a0717051973187317031
private theorem box27686_21_gram1853_checked : box27686_21_gram1853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1852_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1853_run (by decide +kernel)

private def box27686_21_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1852_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896758675617586217621984061a580737692967295418541a62184a092a082a021a08490a980a940984097838173615287a152a1a271527121a0a675a073807391439043607275a140818571a47184715471a3714371a2717651973187317031))).map Grid.toRows)
private def box27686_21_gram1854_run0 : Option (Grid 12) := box27686_21_gram1854_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1854_run0_eq : (box27686_21_gram1852_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896758675617586217621984061a580737692967295418541a62184a092a082a021a08490a980a940984097838173615287a152a1a271527121a0a675a073807391439043607275a140818571a47184715471a3714371a2717651973187317031)) = box27686_21_gram1854_run0 := by decide +kernel

private def box27686_21_gram1854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1854_run0.bind (run row27686Orientation.signs 22 0x76217680618086b960a996b896758675617586217621984061a580737692967295418541a62184a092a082a0))).map Grid.toRows)
private def box27686_21_gram1854_run32 : Option (Grid 12) := box27686_21_gram1854_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1854_run32_eq : (box27686_21_gram1854_run0.bind (run row27686Orientation.signs 22 0x76217680618086b960a996b896758675617586217621984061a580737692967295418541a62184a092a082a0)) = box27686_21_gram1854_run32 := by decide +kernel

private theorem box27686_21_gram1854_run : box27686_21_gram1852_right.bind (run row27686Orientation.signs 54 0x76217680618086b960a996b896758675617586217621984061a580737692967295418541a62184a092a082a021a08490a980a940984097838173615287a152a1a271527121a0a675a073807391439043607275a140818571a47184715471a3714371a2717651973187317031) = box27686_21_gram1854_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x76217680618086b960a996b896758675617586217621984061a580737692967295418541a62184a092a082a021a08490a980a940984097838173615287a152a1a271527121a0a675a073807391439043607275a140818571a47184715471a3714371a2717651973187317031 box27686_21_gram1854_run0_eq (box27686_21_gram1854_run32_eq)

def box27686_21_gram1854 : Tree 12 := .close 54 0x76217680618086b960a996b896758675617586217621984061a580737692967295418541a62184a092a082a021a08490a980a940984097838173615287a152a1a271527121a0a675a073807391439043607275a140818571a47184715471a3714371a2717651973187317031
private theorem box27686_21_gram1854_checked : box27686_21_gram1854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1852_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1854_run (by decide +kernel)

def box27686_21_gram1852 : Tree 12 := .split 19 0xb1838173b793978387a1b398984084a08490403184a043a78173a073807387a175a1a471a051 1 7 (-46677939725959) box27686_21_gram1853 box27686_21_gram1854
private theorem box27686_21_gram1852_checked : box27686_21_gram1852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1851_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1852_run box27686_21_gram1852_left_eq box27686_21_gram1852_right_eq box27686_21_gram1853_checked box27686_21_gram1854_checked

private def box27686_21_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1851_right.bind (run row27686Orientation.signs 11 0xa0514051503184a03270547153717051807387a175a1))).map Grid.toRows)
private def box27686_21_gram1855_run0 : Option (Grid 12) := box27686_21_gram1855_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1855_run0_eq : (box27686_21_gram1851_right.bind (run row27686Orientation.signs 11 0xa0514051503184a03270547153717051807387a175a1)) = box27686_21_gram1855_run0 := by decide +kernel

private theorem box27686_21_gram1855_run : box27686_21_gram1851_right.bind (run row27686Orientation.signs 11 0xa0514051503184a03270547153717051807387a175a1) = box27686_21_gram1855_run0 :=
  box27686_21_gram1855_run0_eq

private def box27686_21_gram1855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1855_run0 0 0 1 7 (-46677939725959) false).map Grid.toRows)
private def box27686_21_gram1855_left : Option (Grid 12) := box27686_21_gram1855_leftRows.map Grid.ofRows
private theorem box27686_21_gram1855_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1855_run0 0 0 1 7 (-46677939725959) false = box27686_21_gram1855_left := by decide +kernel

private def box27686_21_gram1855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1855_run0 0 0 1 7 (-46677939725959) true).map Grid.toRows)
private def box27686_21_gram1855_right : Option (Grid 12) := box27686_21_gram1855_rightRows.map Grid.ofRows
private theorem box27686_21_gram1855_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1855_run0 0 0 1 7 (-46677939725959) true = box27686_21_gram1855_right := by decide +kernel

private def box27686_21_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1855_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783762198409540213086206075615252a195718571547152715031403184a082a08490327021309783857380737653914390436372607287a175a1a47153714371a2713271a07176517051873175317031))).map Grid.toRows)
private def box27686_21_gram1856_run0 : Option (Grid 12) := box27686_21_gram1856_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1856_run0_eq : (box27686_21_gram1855_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783762198409540213086206075615252a195718571547152715031403184a082a08490327021309783857380737653914390436372607287a175a1a47153714371a2713271a07176517051873175317031)) = box27686_21_gram1856_run0 := by decide +kernel

private def box27686_21_gram1856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1856_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967586759783762198409540213086206075615252a1))).map Grid.toRows)
private def box27686_21_gram1856_run32 : Option (Grid 12) := box27686_21_gram1856_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1856_run32_eq : (box27686_21_gram1856_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967586759783762198409540213086206075615252a1)) = box27686_21_gram1856_run32 := by decide +kernel

private theorem box27686_21_gram1856_run : box27686_21_gram1855_left.bind (run row27686Orientation.signs 46 0x86b996b898b6967586759783762198409540213086206075615252a195718571547152715031403184a082a08490327021309783857380737653914390436372607287a175a1a47153714371a2713271a07176517051873175317031) = box27686_21_gram1856_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b6967586759783762198409540213086206075615252a195718571547152715031403184a082a08490327021309783857380737653914390436372607287a175a1a47153714371a2713271a07176517051873175317031 box27686_21_gram1856_run0_eq (box27686_21_gram1856_run32_eq)

def box27686_21_gram1856 : Tree 12 := .close 46 0x86b996b898b6967586759783762198409540213086206075615252a195718571547152715031403184a082a08490327021309783857380737653914390436372607287a175a1a47153714371a2713271a07176517051873175317031
private theorem box27686_21_gram1856_checked : box27686_21_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1855_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1856_run (by decide +kernel)

private def box27686_21_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1855_right.bind (run row27686Orientation.signs 32 0x409898b6967597838671762184a09840213096b861a5a05195415031a621862184a082a0849032709840213097539043a072615252a1957154715371a27152717051403184a084903270213043a732a7a07380739143904375a1a471a3714371705197317031))).map Grid.toRows)
private def box27686_21_gram1857_run0 : Option (Grid 12) := box27686_21_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1857_run0_eq : (box27686_21_gram1855_right.bind (run row27686Orientation.signs 32 0x409898b6967597838671762184a09840213096b861a5a05195415031a621862184a082a0849032709840213097539043a072615252a1957154715371a27152717051403184a084903270213043a732a7a07380739143904375a1a471a3714371705197317031)) = box27686_21_gram1857_run0 := by decide +kernel

private def box27686_21_gram1857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1857_run0.bind (run row27686Orientation.signs 19 0x409898b6967597838671762184a09840213096b861a5a05195415031a621862184a082a08490))).map Grid.toRows)
private def box27686_21_gram1857_run32 : Option (Grid 12) := box27686_21_gram1857_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1857_run32_eq : (box27686_21_gram1857_run0.bind (run row27686Orientation.signs 19 0x409898b6967597838671762184a09840213096b861a5a05195415031a621862184a082a08490)) = box27686_21_gram1857_run32 := by decide +kernel

private theorem box27686_21_gram1857_run : box27686_21_gram1855_right.bind (run row27686Orientation.signs 51 0x409898b6967597838671762184a09840213096b861a5a05195415031a621862184a082a0849032709840213097539043a072615252a1957154715371a27152717051403184a084903270213043a732a7a07380739143904375a1a471a3714371705197317031) = box27686_21_gram1857_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409898b6967597838671762184a09840213096b861a5a05195415031a621862184a082a0849032709840213097539043a072615252a1957154715371a27152717051403184a084903270213043a732a7a07380739143904375a1a471a3714371705197317031 box27686_21_gram1857_run0_eq (box27686_21_gram1857_run32_eq)

def box27686_21_gram1857 : Tree 12 := .close 51 0x409898b6967597838671762184a09840213096b861a5a05195415031a621862184a082a0849032709840213097539043a072615252a1957154715371a27152717051403184a084903270213043a732a7a07380739143904375a1a471a3714371705197317031
private theorem box27686_21_gram1857_checked : box27686_21_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1855_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1857_run (by decide +kernel)

def box27686_21_gram1855 : Tree 12 := .split 11 0xa0514051503184a03270547153717051807387a175a1 1 7 (-46677939725959) box27686_21_gram1856 box27686_21_gram1857
private theorem box27686_21_gram1855_checked : box27686_21_gram1855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1851_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1855_run box27686_21_gram1855_left_eq box27686_21_gram1855_right_eq box27686_21_gram1856_checked box27686_21_gram1857_checked

def box27686_21_gram1851 : Tree 12 := .split 3 0x87a3a3717031 1 10 (104969822908416) box27686_21_gram1852 box27686_21_gram1855
private theorem box27686_21_gram1851_checked : box27686_21_gram1851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1850_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1851_run box27686_21_gram1851_left_eq box27686_21_gram1851_right_eq box27686_21_gram1852_checked box27686_21_gram1855_checked

private def box27686_21_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1850_right.bind (run row27686Orientation.signs 32 0x98b696759541973154318621762182a098402130321086b996b843a796756175807391439043a37287a1a2714051954197315431762184a0984021308620321043a782738173a073807376539143a372615287a1a2715271602184a08490983021306320321084a78073904387a2615282a1a27152714351405154315031602182a0213043a782a7a07380735471a37153713271873175317031))).map Grid.toRows)
private def box27686_21_gram1858_run0 : Option (Grid 12) := box27686_21_gram1858_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1858_run0_eq : (box27686_21_gram1850_right.bind (run row27686Orientation.signs 32 0x98b696759541973154318621762182a098402130321086b996b843a796756175807391439043a37287a1a2714051954197315431762184a0984021308620321043a782738173a073807376539143a372615287a1a2715271602184a08490983021306320321084a78073904387a2615282a1a27152714351405154315031602182a0213043a782a7a07380735471a37153713271873175317031)) = box27686_21_gram1858_run0 := by decide +kernel

private def box27686_21_gram1858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1858_run0.bind (run row27686Orientation.signs 32 0x98b696759541973154318621762182a098402130321086b996b843a796756175807391439043a37287a1a2714051954197315431762184a0984021308620321043a782738173a073807376539143a372615287a1a27152716021))).map Grid.toRows)
private def box27686_21_gram1858_run32 : Option (Grid 12) := box27686_21_gram1858_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1858_run32_eq : (box27686_21_gram1858_run0.bind (run row27686Orientation.signs 32 0x98b696759541973154318621762182a098402130321086b996b843a796756175807391439043a37287a1a2714051954197315431762184a0984021308620321043a782738173a073807376539143a372615287a1a27152716021)) = box27686_21_gram1858_run32 := by decide +kernel

private def box27686_21_gram1858_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1858_run32.bind (run row27686Orientation.signs 13 0x98b696759541973154318621762182a098402130321086b996b8))).map Grid.toRows)
private def box27686_21_gram1858_run64 : Option (Grid 12) := box27686_21_gram1858_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1858_run64_eq : (box27686_21_gram1858_run32.bind (run row27686Orientation.signs 13 0x98b696759541973154318621762182a098402130321086b996b8)) = box27686_21_gram1858_run64 := by decide +kernel

private theorem box27686_21_gram1858_run : box27686_21_gram1850_right.bind (run row27686Orientation.signs 77 0x98b696759541973154318621762182a098402130321086b996b843a796756175807391439043a37287a1a2714051954197315431762184a0984021308620321043a782738173a073807376539143a372615287a1a2715271602184a08490983021306320321084a78073904387a2615282a1a27152714351405154315031602182a0213043a782a7a07380735471a37153713271873175317031) = box27686_21_gram1858_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x98b696759541973154318621762182a098402130321086b996b843a796756175807391439043a37287a1a2714051954197315431762184a0984021308620321043a782738173a073807376539143a372615287a1a2715271602184a08490983021306320321084a78073904387a2615282a1a27152714351405154315031602182a0213043a782a7a07380735471a37153713271873175317031 box27686_21_gram1858_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x98b696759541973154318621762182a098402130321086b996b843a796756175807391439043a37287a1a2714051954197315431762184a0984021308620321043a782738173a073807376539143a372615287a1a27152716021 box27686_21_gram1858_run32_eq (box27686_21_gram1858_run64_eq))

def box27686_21_gram1858 : Tree 12 := .close 77 0x98b696759541973154318621762182a098402130321086b996b843a796756175807391439043a37287a1a2714051954197315431762184a0984021308620321043a782738173a073807376539143a372615287a1a2715271602184a08490983021306320321084a78073904387a2615282a1a27152714351405154315031602182a0213043a782a7a07380735471a37153713271873175317031
private theorem box27686_21_gram1858_checked : box27686_21_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1850_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1858_run (by decide +kernel)

def box27686_21_gram1850 : Tree 12 := .split 18 0xa0515031213032105371a271923021303210a2732173504375a1a4715471a37143713271 3 7 (124793525984646) box27686_21_gram1851 box27686_21_gram1858
private theorem box27686_21_gram1850_checked : box27686_21_gram1850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1849_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1850_run box27686_21_gram1850_left_eq box27686_21_gram1850_right_eq box27686_21_gram1851_checked box27686_21_gram1858_checked

private def box27686_21_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1849_right.bind (run row27686Orientation.signs 3 0xa27375a14371))).map Grid.toRows)
private def box27686_21_gram1859_run0 : Option (Grid 12) := box27686_21_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1859_run0_eq : (box27686_21_gram1849_right.bind (run row27686Orientation.signs 3 0xa27375a14371)) = box27686_21_gram1859_run0 := by decide +kernel

private theorem box27686_21_gram1859_run : box27686_21_gram1849_right.bind (run row27686Orientation.signs 3 0xa27375a14371) = box27686_21_gram1859_run0 :=
  box27686_21_gram1859_run0_eq

private def box27686_21_gram1859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1859_run0 0 0 3 7 (124793525984646) false).map Grid.toRows)
private def box27686_21_gram1859_left : Option (Grid 12) := box27686_21_gram1859_leftRows.map Grid.ofRows
private theorem box27686_21_gram1859_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1859_run0 0 0 3 7 (124793525984646) false = box27686_21_gram1859_left := by decide +kernel

private def box27686_21_gram1859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1859_run0 0 0 3 7 (124793525984646) true).map Grid.toRows)
private def box27686_21_gram1859_right : Option (Grid 12) := box27686_21_gram1859_rightRows.map Grid.ofRows
private theorem box27686_21_gram1859_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1859_run0 0 0 3 7 (124793525984646) true = box27686_21_gram1859_right := by decide +kernel

private def box27686_21_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1859_left.bind (run row27686Orientation.signs 6 0x2130327032a79273a3717031))).map Grid.toRows)
private def box27686_21_gram1860_run0 : Option (Grid 12) := box27686_21_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1860_run0_eq : (box27686_21_gram1859_left.bind (run row27686Orientation.signs 6 0x2130327032a79273a3717031)) = box27686_21_gram1860_run0 := by decide +kernel

private theorem box27686_21_gram1860_run : box27686_21_gram1859_left.bind (run row27686Orientation.signs 6 0x2130327032a79273a3717031) = box27686_21_gram1860_run0 :=
  box27686_21_gram1860_run0_eq

private def box27686_21_gram1860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1860_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1860_left : Option (Grid 12) := box27686_21_gram1860_leftRows.map Grid.ofRows
private theorem box27686_21_gram1860_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1860_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1860_left := by decide +kernel

private def box27686_21_gram1860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1860_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1860_right : Option (Grid 12) := box27686_21_gram1860_rightRows.map Grid.ofRows
private theorem box27686_21_gram1860_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1860_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1860_right := by decide +kernel

private def box27686_21_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1860_left.bind (run row27686Orientation.signs 8 0x43909830405150735471807387a175a1))).map Grid.toRows)
private def box27686_21_gram1861_run0 : Option (Grid 12) := box27686_21_gram1861_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1861_run0_eq : (box27686_21_gram1860_left.bind (run row27686Orientation.signs 8 0x43909830405150735471807387a175a1)) = box27686_21_gram1861_run0 := by decide +kernel

private theorem box27686_21_gram1861_run : box27686_21_gram1860_left.bind (run row27686Orientation.signs 8 0x43909830405150735471807387a175a1) = box27686_21_gram1861_run0 :=
  box27686_21_gram1861_run0_eq

private def box27686_21_gram1861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1861_run0 0 0 1 7 (-32193048036893) false).map Grid.toRows)
private def box27686_21_gram1861_left : Option (Grid 12) := box27686_21_gram1861_leftRows.map Grid.ofRows
private theorem box27686_21_gram1861_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1861_run0 0 0 1 7 (-32193048036893) false = box27686_21_gram1861_left := by decide +kernel

private def box27686_21_gram1861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1861_run0 0 0 1 7 (-32193048036893) true).map Grid.toRows)
private def box27686_21_gram1861_right : Option (Grid 12) := box27686_21_gram1861_rightRows.map Grid.ofRows
private theorem box27686_21_gram1861_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1861_run0 0 0 1 7 (-32193048036893) true = box27686_21_gram1861_right := by decide +kernel

private def box27686_21_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1861_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792b781b281b197b175b597b792b781b281b297b175978387a1b781b597b197b78182a0b1a0b740b098b197b084b793b08381738073b79292a09840b398975387a1a2715271954184a08490a9409840213080739143904354715371403184a08490327084a743a732a7a98397838173a073a07287a175a1a471a371437187317031))).map Grid.toRows)
private def box27686_21_gram1862_run0 : Option (Grid 12) := box27686_21_gram1862_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1862_run0_eq : (box27686_21_gram1861_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792b781b281b197b175b597b792b781b281b297b175978387a1b781b597b197b78182a0b1a0b740b098b197b084b793b08381738073b79292a09840b398975387a1a2715271954184a08490a9409840213080739143904354715371403184a08490327084a743a732a7a98397838173a073a07287a175a1a471a371437187317031)) = box27686_21_gram1862_run0 := by decide +kernel

private def box27686_21_gram1862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1862_run0.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792b781b281b197b175b597b792b781b281b297b175978387a1b781b597b197b78182a0b1a0b740b098b197b084b793b08381738073b79292a09840b398975387a1))).map Grid.toRows)
private def box27686_21_gram1862_run32 : Option (Grid 12) := box27686_21_gram1862_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1862_run32_eq : (box27686_21_gram1862_run0.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792b781b281b197b175b597b792b781b281b297b175978387a1b781b597b197b78182a0b1a0b740b098b197b084b793b08381738073b79292a09840b398975387a1)) = box27686_21_gram1862_run32 := by decide +kernel

private def box27686_21_gram1862_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1862_run32.bind (run row27686Orientation.signs 21 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792))).map Grid.toRows)
private def box27686_21_gram1862_run64 : Option (Grid 12) := box27686_21_gram1862_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1862_run64_eq : (box27686_21_gram1862_run32.bind (run row27686Orientation.signs 21 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792)) = box27686_21_gram1862_run64 := by decide +kernel

private theorem box27686_21_gram1862_run : box27686_21_gram1861_left.bind (run row27686Orientation.signs 85 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792b781b281b197b175b597b792b781b281b297b175978387a1b781b597b197b78182a0b1a0b740b098b197b084b793b08381738073b79292a09840b398975387a1a2715271954184a08490a9409840213080739143904354715371403184a08490327084a743a732a7a98397838173a073a07287a175a1a471a371437187317031) = box27686_21_gram1862_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792b781b281b197b175b597b792b781b281b297b175978387a1b781b597b197b78182a0b1a0b740b098b197b084b793b08381738073b79292a09840b398975387a1a2715271954184a08490a9409840213080739143904354715371403184a08490327084a743a732a7a98397838173a073a07287a175a1a471a371437187317031 box27686_21_gram1862_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792b781b281b197b175b597b792b781b281b297b175978387a1b781b597b197b78182a0b1a0b740b098b197b084b793b08381738073b79292a09840b398975387a1 box27686_21_gram1862_run32_eq (box27686_21_gram1862_run64_eq))

def box27686_21_gram1862 : Tree 12 := .close 85 0x21b66175b265b562b2817621b597b19752b6b265b7927692b562b1626152b781b281b597b19752b6b792b781b281b197b175b597b792b781b281b297b175978387a1b781b597b197b78182a0b1a0b740b098b197b084b793b08381738073b79292a09840b398975387a1a2715271954184a08490a9409840213080739143904354715371403184a08490327084a743a732a7a98397838173a073a07287a175a1a471a371437187317031
private theorem box27686_21_gram1862_checked : box27686_21_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1861_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1862_run (by decide +kernel)

private def box27686_21_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1861_right.bind (run row27686Orientation.signs 32 0x81628132826182a02130321086b996b821a7967586756175a27197418621762198a082a02130321021a7857390437692615252a1a971957185715371a27152719731923192a0a9402130321032a721a7a983a07380739143a07275a1a3714371a27197417031))).map Grid.toRows)
private def box27686_21_gram1863_run0 : Option (Grid 12) := box27686_21_gram1863_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1863_run0_eq : (box27686_21_gram1861_right.bind (run row27686Orientation.signs 32 0x81628132826182a02130321086b996b821a7967586756175a27197418621762198a082a02130321021a7857390437692615252a1a971957185715371a27152719731923192a0a9402130321032a721a7a983a07380739143a07275a1a3714371a27197417031)) = box27686_21_gram1863_run0 := by decide +kernel

private def box27686_21_gram1863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1863_run0.bind (run row27686Orientation.signs 19 0x81628132826182a02130321086b996b821a7967586756175a27197418621762198a082a02130))).map Grid.toRows)
private def box27686_21_gram1863_run32 : Option (Grid 12) := box27686_21_gram1863_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1863_run32_eq : (box27686_21_gram1863_run0.bind (run row27686Orientation.signs 19 0x81628132826182a02130321086b996b821a7967586756175a27197418621762198a082a02130)) = box27686_21_gram1863_run32 := by decide +kernel

private theorem box27686_21_gram1863_run : box27686_21_gram1861_right.bind (run row27686Orientation.signs 51 0x81628132826182a02130321086b996b821a7967586756175a27197418621762198a082a02130321021a7857390437692615252a1a971957185715371a27152719731923192a0a9402130321032a721a7a983a07380739143a07275a1a3714371a27197417031) = box27686_21_gram1863_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81628132826182a02130321086b996b821a7967586756175a27197418621762198a082a02130321021a7857390437692615252a1a971957185715371a27152719731923192a0a9402130321032a721a7a983a07380739143a07275a1a3714371a27197417031 box27686_21_gram1863_run0_eq (box27686_21_gram1863_run32_eq)

def box27686_21_gram1863 : Tree 12 := .close 51 0x81628132826182a02130321086b996b821a7967586756175a27197418621762198a082a02130321021a7857390437692615252a1a971957185715371a27152719731923192a0a9402130321032a721a7a983a07380739143a07275a1a3714371a27197417031
private theorem box27686_21_gram1863_checked : box27686_21_gram1863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1861_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1863_run (by decide +kernel)

def box27686_21_gram1861 : Tree 12 := .split 8 0x43909830405150735471807387a175a1 1 7 (-32193048036893) box27686_21_gram1862 box27686_21_gram1863
private theorem box27686_21_gram1861_checked : box27686_21_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1860_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1861_run box27686_21_gram1861_left_eq box27686_21_gram1861_right_eq box27686_21_gram1862_checked box27686_21_gram1863_checked

private def box27686_21_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1860_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671762163212130321032a721a7617587a39753a372a271974195417621a3212130321021a79143615252a1a271527121306320321021a776a2a2719830213032a7807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1864_run0 : Option (Grid 12) := box27686_21_gram1864_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1864_run0_eq : (box27686_21_gram1860_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671762163212130321032a721a7617587a39753a372a271974195417621a3212130321021a79143615252a1a271527121306320321021a776a2a2719830213032a7807387a175a154a1a471a371)) = box27686_21_gram1864_run0 := by decide +kernel

private def box27686_21_gram1864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1864_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696718671762163212130321032a721a7))).map Grid.toRows)
private def box27686_21_gram1864_run32 : Option (Grid 12) := box27686_21_gram1864_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1864_run32_eq : (box27686_21_gram1864_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696718671762163212130321032a721a7)) = box27686_21_gram1864_run32 := by decide +kernel

private theorem box27686_21_gram1864_run : box27686_21_gram1860_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696718671762163212130321032a721a7617587a39753a372a271974195417621a3212130321021a79143615252a1a271527121306320321021a776a2a2719830213032a7807387a175a154a1a471a371) = box27686_21_gram1864_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696718671762163212130321032a721a7617587a39753a372a271974195417621a3212130321021a79143615252a1a271527121306320321021a776a2a2719830213032a7807387a175a154a1a471a371 box27686_21_gram1864_run0_eq (box27686_21_gram1864_run32_eq)

def box27686_21_gram1864 : Tree 12 := .close 44 0x63b996b8b39898b696718671762163212130321032a721a7617587a39753a372a271974195417621a3212130321021a79143615252a1a271527121306320321021a776a2a2719830213032a7807387a175a154a1a471a371
private theorem box27686_21_gram1864_checked : box27686_21_gram1864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1860_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1864_run (by decide +kernel)

def box27686_21_gram1860 : Tree 12 := .split 6 0x2130327032a79273a3717031 1 10 (104969822908416) box27686_21_gram1861 box27686_21_gram1864
private theorem box27686_21_gram1860_checked : box27686_21_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1859_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1860_run box27686_21_gram1860_left_eq box27686_21_gram1860_right_eq box27686_21_gram1861_checked box27686_21_gram1864_checked

private def box27686_21_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1859_right.bind (run row27686Orientation.signs 28 0x21303210914390434390213032109741973192314031213032109143439021303210213032109043213032a792745073a371437187317031))).map Grid.toRows)
private def box27686_21_gram1865_run0 : Option (Grid 12) := box27686_21_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1865_run0_eq : (box27686_21_gram1859_right.bind (run row27686Orientation.signs 28 0x21303210914390434390213032109741973192314031213032109143439021303210213032109043213032a792745073a371437187317031)) = box27686_21_gram1865_run0 := by decide +kernel

private theorem box27686_21_gram1865_run : box27686_21_gram1859_right.bind (run row27686Orientation.signs 28 0x21303210914390434390213032109741973192314031213032109143439021303210213032109043213032a792745073a371437187317031) = box27686_21_gram1865_run0 :=
  box27686_21_gram1865_run0_eq

private def box27686_21_gram1865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1865_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1865_left : Option (Grid 12) := box27686_21_gram1865_leftRows.map Grid.ofRows
private theorem box27686_21_gram1865_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1865_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1865_left := by decide +kernel

private def box27686_21_gram1865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1865_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1865_right : Option (Grid 12) := box27686_21_gram1865_rightRows.map Grid.ofRows
private theorem box27686_21_gram1865_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1865_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1865_right := by decide +kernel

private def box27686_21_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1865_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617587a185a1867176219830851061a581738073769287a15031a62192a0a9809830817380736072615287a195715371527170518173a07387a175a152a1a971a371a271a051a941))).map Grid.toRows)
private def box27686_21_gram1866_run0 : Option (Grid 12) := box27686_21_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1866_run0_eq : (box27686_21_gram1865_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617587a185a1867176219830851061a581738073769287a15031a62192a0a9809830817380736072615287a195715371527170518173a07387a175a152a1a971a371a271a051a941)) = box27686_21_gram1866_run0 := by decide +kernel

private def box27686_21_gram1866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1866_run0.bind (run row27686Orientation.signs 11 0x70627681608186b996b896758675617587a185a18671))).map Grid.toRows)
private def box27686_21_gram1866_run32 : Option (Grid 12) := box27686_21_gram1866_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1866_run32_eq : (box27686_21_gram1866_run0.bind (run row27686Orientation.signs 11 0x70627681608186b996b896758675617587a185a18671)) = box27686_21_gram1866_run32 := by decide +kernel

private theorem box27686_21_gram1866_run : box27686_21_gram1865_left.bind (run row27686Orientation.signs 43 0x70627681608186b996b896758675617587a185a1867176219830851061a581738073769287a15031a62192a0a9809830817380736072615287a195715371527170518173a07387a175a152a1a971a371a271a051a941) = box27686_21_gram1866_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x70627681608186b996b896758675617587a185a1867176219830851061a581738073769287a15031a62192a0a9809830817380736072615287a195715371527170518173a07387a175a152a1a971a371a271a051a941 box27686_21_gram1866_run0_eq (box27686_21_gram1866_run32_eq)

def box27686_21_gram1866 : Tree 12 := .close 43 0x70627681608186b996b896758675617587a185a1867176219830851061a581738073769287a15031a62192a0a9809830817380736072615287a195715371527170518173a07387a175a152a1a971a371a271a051a941
private theorem box27686_21_gram1866_checked : box27686_21_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1865_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1866_run (by decide +kernel)

private def box27686_21_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1865_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_21_gram1867_run0 : Option (Grid 12) := box27686_21_gram1867_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1867_run0_eq : (box27686_21_gram1865_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_21_gram1867_run0 := by decide +kernel

private theorem box27686_21_gram1867_run : box27686_21_gram1865_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_21_gram1867_run0 :=
  box27686_21_gram1867_run0_eq

def box27686_21_gram1867 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_21_gram1867_checked : box27686_21_gram1867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1865_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1867_run (by decide +kernel)

def box27686_21_gram1865 : Tree 12 := .split 28 0x21303210914390434390213032109741973192314031213032109143439021303210213032109043213032a792745073a371437187317031 1 10 (104969822908416) box27686_21_gram1866 box27686_21_gram1867
private theorem box27686_21_gram1865_checked : box27686_21_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1859_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1865_run box27686_21_gram1865_left_eq box27686_21_gram1865_right_eq box27686_21_gram1866_checked box27686_21_gram1867_checked

def box27686_21_gram1859 : Tree 12 := .split 3 0xa27375a14371 3 7 (124793525984646) box27686_21_gram1860 box27686_21_gram1865
private theorem box27686_21_gram1859_checked : box27686_21_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1849_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1859_run box27686_21_gram1859_left_eq box27686_21_gram1859_right_eq box27686_21_gram1860_checked box27686_21_gram1865_checked

def box27686_21_gram1849 : Tree 12 := .split 0 0x0 1 7 (-39435493881426) box27686_21_gram1850 box27686_21_gram1859
theorem box27686_21_gram1849_checked : box27686_21_gram1849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1829_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1849_run box27686_21_gram1849_left_eq box27686_21_gram1849_right_eq box27686_21_gram1850_checked box27686_21_gram1859_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
