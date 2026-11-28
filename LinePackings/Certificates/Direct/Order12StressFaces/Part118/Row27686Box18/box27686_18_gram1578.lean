module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram1578_run : box27686_18_gram1577_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1577_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1577_left

private def box27686_18_gram1578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1577_left 0 0 1 7 (-38537042007360) false).map Grid.toRows)
private def box27686_18_gram1578_left : Option (Grid 12) := box27686_18_gram1578_leftRows.map Grid.ofRows
private theorem box27686_18_gram1578_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1577_left 0 0 1 7 (-38537042007360) false = box27686_18_gram1578_left := by decide +kernel

private def box27686_18_gram1578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1577_left 0 0 1 7 (-38537042007360) true).map Grid.toRows)
private def box27686_18_gram1578_right : Option (Grid 12) := box27686_18_gram1578_rightRows.map Grid.ofRows
private theorem box27686_18_gram1578_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1577_left 0 0 1 7 (-38537042007360) true = box27686_18_gram1578_right := by decide +kernel

private def box27686_18_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1578_left.bind (run row27686Orientation.signs 25 0x87a1b193b1839031b398984091834081847184909840b783817387a14081847184a781738073914387a1a471437187317031))).map Grid.toRows)
private def box27686_18_gram1579_run0 : Option (Grid 12) := box27686_18_gram1579_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1579_run0_eq : (box27686_18_gram1578_left.bind (run row27686Orientation.signs 25 0x87a1b193b1839031b398984091834081847184909840b783817387a14081847184a781738073914387a1a471437187317031)) = box27686_18_gram1579_run0 := by decide +kernel

private theorem box27686_18_gram1579_run : box27686_18_gram1578_left.bind (run row27686Orientation.signs 25 0x87a1b193b1839031b398984091834081847184909840b783817387a14081847184a781738073914387a1a471437187317031) = box27686_18_gram1579_run0 :=
  box27686_18_gram1579_run0_eq

private def box27686_18_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1579_run0 0 0 3 7 (123935513782741) false).map Grid.toRows)
private def box27686_18_gram1579_left : Option (Grid 12) := box27686_18_gram1579_leftRows.map Grid.ofRows
private theorem box27686_18_gram1579_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1579_run0 0 0 3 7 (123935513782741) false = box27686_18_gram1579_left := by decide +kernel

private def box27686_18_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1579_run0 0 0 3 7 (123935513782741) true).map Grid.toRows)
private def box27686_18_gram1579_right : Option (Grid 12) := box27686_18_gram1579_rightRows.map Grid.ofRows
private theorem box27686_18_gram1579_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1579_run0 0 0 3 7 (123935513782741) true = box27686_18_gram1579_right := by decide +kernel

private def box27686_18_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1579_left.bind (run row27686Orientation.signs 32 0x87b187a1b721b18021808270b198b09882a771847084a17491748174978381738073b07287a1b781b28170814081847187418490a4802180984082a7b197a08781939783918382738173807387a1b781a081408184719741874190318490b198b1979174978391838173a0738073b7817031))).map Grid.toRows)
private def box27686_18_gram1580_run0 : Option (Grid 12) := box27686_18_gram1580_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1580_run0_eq : (box27686_18_gram1579_left.bind (run row27686Orientation.signs 32 0x87b187a1b721b18021808270b198b09882a771847084a17491748174978381738073b07287a1b781b28170814081847187418490a4802180984082a7b197a08781939783918382738173807387a1b781a081408184719741874190318490b198b1979174978391838173a0738073b7817031)) = box27686_18_gram1580_run0 := by decide +kernel

private def box27686_18_gram1580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1580_run0.bind (run row27686Orientation.signs 25 0x87b187a1b721b18021808270b198b09882a771847084a17491748174978381738073b07287a1b781b2817081408184718741))).map Grid.toRows)
private def box27686_18_gram1580_run32 : Option (Grid 12) := box27686_18_gram1580_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1580_run32_eq : (box27686_18_gram1580_run0.bind (run row27686Orientation.signs 25 0x87b187a1b721b18021808270b198b09882a771847084a17491748174978381738073b07287a1b781b2817081408184718741)) = box27686_18_gram1580_run32 := by decide +kernel

private theorem box27686_18_gram1580_run : box27686_18_gram1579_left.bind (run row27686Orientation.signs 57 0x87b187a1b721b18021808270b198b09882a771847084a17491748174978381738073b07287a1b781b28170814081847187418490a4802180984082a7b197a08781939783918382738173807387a1b781a081408184719741874190318490b198b1979174978391838173a0738073b7817031) = box27686_18_gram1580_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x87b187a1b721b18021808270b198b09882a771847084a17491748174978381738073b07287a1b781b28170814081847187418490a4802180984082a7b197a08781939783918382738173807387a1b781a081408184719741874190318490b198b1979174978391838173a0738073b7817031 box27686_18_gram1580_run0_eq (box27686_18_gram1580_run32_eq)

def box27686_18_gram1580 : Tree 12 := .close 57 0x87b187a1b721b18021808270b198b09882a771847084a17491748174978381738073b07287a1b781b28170814081847187418490a4802180984082a7b197a08781939783918382738173807387a1b781a081408184719741874190318490b198b1979174978391838173a0738073b7817031
private theorem box27686_18_gram1580_checked : box27686_18_gram1580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1579_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1580_run (by decide +kernel)

private def box27686_18_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1579_right.bind (run row27686Orientation.signs 19 0xb182b162615252a1b281a271827121808270b19882a781a77183708382738173807387317031))).map Grid.toRows)
private def box27686_18_gram1581_run0 : Option (Grid 12) := box27686_18_gram1581_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1581_run0_eq : (box27686_18_gram1579_right.bind (run row27686Orientation.signs 19 0xb182b162615252a1b281a271827121808270b19882a781a77183708382738173807387317031)) = box27686_18_gram1581_run0 := by decide +kernel

private theorem box27686_18_gram1581_run : box27686_18_gram1579_right.bind (run row27686Orientation.signs 19 0xb182b162615252a1b281a271827121808270b19882a781a77183708382738173807387317031) = box27686_18_gram1581_run0 :=
  box27686_18_gram1581_run0_eq

def box27686_18_gram1581 : Tree 12 := .close 19 0xb182b162615252a1b281a271827121808270b19882a781a77183708382738173807387317031
private theorem box27686_18_gram1581_checked : box27686_18_gram1581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1579_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1581_run (by decide +kernel)

def box27686_18_gram1579 : Tree 12 := .split 25 0x87a1b193b1839031b398984091834081847184909840b783817387a14081847184a781738073914387a1a471437187317031 3 7 (123935513782741) box27686_18_gram1580 box27686_18_gram1581
private theorem box27686_18_gram1579_checked : box27686_18_gram1579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1578_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1579_run box27686_18_gram1579_left_eq box27686_18_gram1579_right_eq box27686_18_gram1580_checked box27686_18_gram1581_checked

private def box27686_18_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1578_right.bind (run row27686Orientation.signs 6 0x87a1a27391435043a3714371))).map Grid.toRows)
private def box27686_18_gram1582_run0 : Option (Grid 12) := box27686_18_gram1582_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1582_run0_eq : (box27686_18_gram1578_right.bind (run row27686Orientation.signs 6 0x87a1a27391435043a3714371)) = box27686_18_gram1582_run0 := by decide +kernel

private theorem box27686_18_gram1582_run : box27686_18_gram1578_right.bind (run row27686Orientation.signs 6 0x87a1a27391435043a3714371) = box27686_18_gram1582_run0 :=
  box27686_18_gram1582_run0_eq

private def box27686_18_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1582_run0 0 0 3 7 (123935513782741) false).map Grid.toRows)
private def box27686_18_gram1582_left : Option (Grid 12) := box27686_18_gram1582_leftRows.map Grid.ofRows
private theorem box27686_18_gram1582_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1582_run0 0 0 3 7 (123935513782741) false = box27686_18_gram1582_left := by decide +kernel

private def box27686_18_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1582_run0 0 0 3 7 (123935513782741) true).map Grid.toRows)
private def box27686_18_gram1582_right : Option (Grid 12) := box27686_18_gram1582_rightRows.map Grid.ofRows
private theorem box27686_18_gram1582_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1582_run0 0 0 3 7 (123935513782741) true = box27686_18_gram1582_right := by decide +kernel

private def box27686_18_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1582_left.bind (run row27686Orientation.signs 6 0x2173807332709273a0737031))).map Grid.toRows)
private def box27686_18_gram1583_run0 : Option (Grid 12) := box27686_18_gram1583_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1583_run0_eq : (box27686_18_gram1582_left.bind (run row27686Orientation.signs 6 0x2173807332709273a0737031)) = box27686_18_gram1583_run0 := by decide +kernel

private theorem box27686_18_gram1583_run : box27686_18_gram1582_left.bind (run row27686Orientation.signs 6 0x2173807332709273a0737031) = box27686_18_gram1583_run0 :=
  box27686_18_gram1583_run0_eq

private def box27686_18_gram1583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1583_run0 0 0 1 10 (80811193547057) false).map Grid.toRows)
private def box27686_18_gram1583_left : Option (Grid 12) := box27686_18_gram1583_leftRows.map Grid.ofRows
private theorem box27686_18_gram1583_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1583_run0 0 0 1 10 (80811193547057) false = box27686_18_gram1583_left := by decide +kernel

private def box27686_18_gram1583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1583_run0 0 0 1 10 (80811193547057) true).map Grid.toRows)
private def box27686_18_gram1583_right : Option (Grid 12) := box27686_18_gram1583_rightRows.map Grid.ofRows
private theorem box27686_18_gram1583_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1583_run0 0 0 1 10 (80811193547057) true = box27686_18_gram1583_right := by decide +kernel

private def box27686_18_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1583_left.bind (run row27686Orientation.signs 32 0x64724297b197b78192a021a0b183a081a27121a084904390a9803270b39897838173807387a1a0817081a971a2714051983197319031b193b78391838173807387a150a1a081547121a0a9809830b3a8b0a88173a073807387a175a1a081a371a271))).map Grid.toRows)
private def box27686_18_gram1584_run0 : Option (Grid 12) := box27686_18_gram1584_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1584_run0_eq : (box27686_18_gram1583_left.bind (run row27686Orientation.signs 32 0x64724297b197b78192a021a0b183a081a27121a084904390a9803270b39897838173807387a1a0817081a971a2714051983197319031b193b78391838173807387a150a1a081547121a0a9809830b3a8b0a88173a073807387a175a1a081a371a271)) = box27686_18_gram1584_run0 := by decide +kernel

private def box27686_18_gram1584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1584_run0.bind (run row27686Orientation.signs 17 0x64724297b197b78192a021a0b183a081a27121a084904390a9803270b39897838173))).map Grid.toRows)
private def box27686_18_gram1584_run32 : Option (Grid 12) := box27686_18_gram1584_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1584_run32_eq : (box27686_18_gram1584_run0.bind (run row27686Orientation.signs 17 0x64724297b197b78192a021a0b183a081a27121a084904390a9803270b39897838173)) = box27686_18_gram1584_run32 := by decide +kernel

private theorem box27686_18_gram1584_run : box27686_18_gram1583_left.bind (run row27686Orientation.signs 49 0x64724297b197b78192a021a0b183a081a27121a084904390a9803270b39897838173807387a1a0817081a971a2714051983197319031b193b78391838173807387a150a1a081547121a0a9809830b3a8b0a88173a073807387a175a1a081a371a271) = box27686_18_gram1584_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x64724297b197b78192a021a0b183a081a27121a084904390a9803270b39897838173807387a1a0817081a971a2714051983197319031b193b78391838173807387a150a1a081547121a0a9809830b3a8b0a88173a073807387a175a1a081a371a271 box27686_18_gram1584_run0_eq (box27686_18_gram1584_run32_eq)

private def box27686_18_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1584_run32 0 0 1 7 (-30927224434637) false).map Grid.toRows)
private def box27686_18_gram1584_left : Option (Grid 12) := box27686_18_gram1584_leftRows.map Grid.ofRows
private theorem box27686_18_gram1584_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1584_run32 0 0 1 7 (-30927224434637) false = box27686_18_gram1584_left := by decide +kernel

private def box27686_18_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1584_run32 0 0 1 7 (-30927224434637) true).map Grid.toRows)
private def box27686_18_gram1584_right : Option (Grid 12) := box27686_18_gram1584_rightRows.map Grid.ofRows
private theorem box27686_18_gram1584_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1584_run32 0 0 1 7 (-30927224434637) true = box27686_18_gram1584_right := by decide +kernel

private def box27686_18_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1584_left.bind (run row27686Orientation.signs 30 0x80b990b89843b072b781b28170818471827121a0b180b09882a7b297b197978391838173a0738073984387a184a1b781a471a3714371973187317031))).map Grid.toRows)
private def box27686_18_gram1585_run0 : Option (Grid 12) := box27686_18_gram1585_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1585_run0_eq : (box27686_18_gram1584_left.bind (run row27686Orientation.signs 30 0x80b990b89843b072b781b28170818471827121a0b180b09882a7b297b197978391838173a0738073984387a184a1b781a471a3714371973187317031)) = box27686_18_gram1585_run0 := by decide +kernel

private theorem box27686_18_gram1585_run : box27686_18_gram1584_left.bind (run row27686Orientation.signs 30 0x80b990b89843b072b781b28170818471827121a0b180b09882a7b297b197978391838173a0738073984387a184a1b781a471a3714371973187317031) = box27686_18_gram1585_run0 :=
  box27686_18_gram1585_run0_eq

def box27686_18_gram1585 : Tree 12 := .close 30 0x80b990b89843b072b781b28170818471827121a0b180b09882a7b297b197978391838173a0738073984387a184a1b781a471a3714371973187317031
private theorem box27686_18_gram1585_checked : box27686_18_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1584_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1585_run (by decide +kernel)

private def box27686_18_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1584_right.bind (run row27686Orientation.signs 32 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072b781b281b271827192a021a08490864086b996b8b197807364539143b7929672637287a184a182a1b781547163715371a271765198319731403192a021a0439032708640b2974297b1976175a983978382738173a07380736453914390436372607287a175a184a1b781a971a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_18_gram1586_run0 : Option (Grid 12) := box27686_18_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1586_run0_eq : (box27686_18_gram1584_right.bind (run row27686Orientation.signs 32 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072b781b281b271827192a021a08490864086b996b8b197807364539143b7929672637287a184a182a1b781547163715371a271765198319731403192a021a0439032708640b2974297b1976175a983978382738173a07380736453914390436372607287a175a184a1b781a971a4715471a371637153714371a271765197317031)) = box27686_18_gram1586_run0 := by decide +kernel

private def box27686_18_gram1586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1586_run0.bind (run row27686Orientation.signs 32 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072b781b281b271827192a021a08490864086b996b8b197807364539143b7929672637287a184a182a1b781547163715371a271765198319731403192a021a04390))).map Grid.toRows)
private def box27686_18_gram1586_run32 : Option (Grid 12) := box27686_18_gram1586_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1586_run32_eq : (box27686_18_gram1586_run0.bind (run row27686Orientation.signs 32 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072b781b281b271827192a021a08490864086b996b8b197807364539143b7929672637287a184a182a1b781547163715371a271765198319731403192a021a04390)) = box27686_18_gram1586_run32 := by decide +kernel

private def box27686_18_gram1586_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1586_run32.bind (run row27686Orientation.signs 16 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072))).map Grid.toRows)
private def box27686_18_gram1586_run64 : Option (Grid 12) := box27686_18_gram1586_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1586_run64_eq : (box27686_18_gram1586_run32.bind (run row27686Orientation.signs 16 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072)) = box27686_18_gram1586_run64 := by decide +kernel

private theorem box27686_18_gram1586_run : box27686_18_gram1584_right.bind (run row27686Orientation.signs 80 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072b781b281b271827192a021a08490864086b996b8b197807364539143b7929672637287a184a182a1b781547163715371a271765198319731403192a021a0439032708640b2974297b1976175a983978382738173a07380736453914390436372607287a175a184a1b781a971a4715471a371637153714371a271765197317031) = box27686_18_gram1586_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072b781b281b271827192a021a08490864086b996b8b197807364539143b7929672637287a184a182a1b781547163715371a271765198319731403192a021a0439032708640b2974297b1976175a983978382738173a07380736453914390436372607287a175a184a1b781a971a4715471a371637153714371a271765197317031 box27686_18_gram1586_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072b781b281b271827192a021a08490864086b996b8b197807364539143b7929672637287a184a182a1b781547163715371a271765198319731403192a021a04390 box27686_18_gram1586_run32_eq (box27686_18_gram1586_run64_eq))

def box27686_18_gram1586 : Tree 12 := .close 80 0x6082607282712180862086b976b996b860b8b09882b66084b79296726472b072b781b281b271827192a021a08490864086b996b8b197807364539143b7929672637287a184a182a1b781547163715371a271765198319731403192a021a0439032708640b2974297b1976175a983978382738173a07380736453914390436372607287a175a184a1b781a971a4715471a371637153714371a271765197317031
private theorem box27686_18_gram1586_checked : box27686_18_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1584_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1586_run (by decide +kernel)

def box27686_18_gram1584 : Tree 12 := .split 49 0x64724297b197b78192a021a0b183a081a27121a084904390a9803270b39897838173807387a1a0817081a971a2714051983197319031b193b78391838173807387a150a1a081547121a0a9809830b3a8b0a88173a073807387a175a1a081a371a271 1 7 (-30927224434637) box27686_18_gram1585 box27686_18_gram1586
private theorem box27686_18_gram1584_checked : box27686_18_gram1584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1583_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1584_run box27686_18_gram1584_left_eq box27686_18_gram1584_right_eq box27686_18_gram1585_checked box27686_18_gram1586_checked

private def box27686_18_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1583_right.bind (run row27686Orientation.signs 10 0xa081847387a143909830405154718173507375a1))).map Grid.toRows)
private def box27686_18_gram1587_run0 : Option (Grid 12) := box27686_18_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1587_run0_eq : (box27686_18_gram1583_right.bind (run row27686Orientation.signs 10 0xa081847387a143909830405154718173507375a1)) = box27686_18_gram1587_run0 := by decide +kernel

private theorem box27686_18_gram1587_run : box27686_18_gram1583_right.bind (run row27686Orientation.signs 10 0xa081847387a143909830405154718173507375a1) = box27686_18_gram1587_run0 :=
  box27686_18_gram1587_run0_eq

private def box27686_18_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1587_run0 0 0 1 7 (-30927224434637) false).map Grid.toRows)
private def box27686_18_gram1587_left : Option (Grid 12) := box27686_18_gram1587_leftRows.map Grid.ofRows
private theorem box27686_18_gram1587_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1587_run0 0 0 1 7 (-30927224434637) false = box27686_18_gram1587_left := by decide +kernel

private def box27686_18_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1587_run0 0 0 1 7 (-30927224434637) true).map Grid.toRows)
private def box27686_18_gram1587_right : Option (Grid 12) := box27686_18_gram1587_rightRows.map Grid.ofRows
private theorem box27686_18_gram1587_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1587_run0 0 0 1 7 (-30927224434637) true = box27686_18_gram1587_right := by decide +kernel

private def box27686_18_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1587_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a68580738571a980a9409840864086b996b89672647287a1408184718541973192a042a08490a980a940984086406084918381738073645390436472637287a142a1a08140818471547153714371a271765184a021a084903270984043a78173a0738073607287a175a184a1a471a3716371a271327187317031))).map Grid.toRows)
private def box27686_18_gram1588_run0 : Option (Grid 12) := box27686_18_gram1588_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1588_run0_eq : (box27686_18_gram1587_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a68580738571a980a9409840864086b996b89672647287a1408184718541973192a042a08490a980a940984086406084918381738073645390436472637287a142a1a08140818471547153714371a271765184a021a084903270984043a78173a0738073607287a175a184a1a471a3716371a271327187317031)) = box27686_18_gram1588_run0 := by decide +kernel

private def box27686_18_gram1588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1588_run0.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a68580738571a980a9409840864086b996b89672647287a1408184718541973192a042a08490a980a94098408640608491838173807364539043))).map Grid.toRows)
private def box27686_18_gram1588_run32 : Option (Grid 12) := box27686_18_gram1588_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1588_run32_eq : (box27686_18_gram1588_run0.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a68580738571a980a9409840864086b996b89672647287a1408184718541973192a042a08490a980a94098408640608491838173807364539043)) = box27686_18_gram1588_run32 := by decide +kernel

private def box27686_18_gram1588_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1588_run32.bind (run row27686Orientation.signs 2 0x76807620))).map Grid.toRows)
private def box27686_18_gram1588_run64 : Option (Grid 12) := box27686_18_gram1588_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1588_run64_eq : (box27686_18_gram1588_run32.bind (run row27686Orientation.signs 2 0x76807620)) = box27686_18_gram1588_run64 := by decide +kernel

private theorem box27686_18_gram1588_run : box27686_18_gram1587_left.bind (run row27686Orientation.signs 66 0x7680762086b960a996b8a68580738571a980a9409840864086b996b89672647287a1408184718541973192a042a08490a980a940984086406084918381738073645390436472637287a142a1a08140818471547153714371a271765184a021a084903270984043a78173a0738073607287a175a184a1a471a3716371a271327187317031) = box27686_18_gram1588_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x7680762086b960a996b8a68580738571a980a9409840864086b996b89672647287a1408184718541973192a042a08490a980a940984086406084918381738073645390436472637287a142a1a08140818471547153714371a271765184a021a084903270984043a78173a0738073607287a175a184a1a471a3716371a271327187317031 box27686_18_gram1588_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x7680762086b960a996b8a68580738571a980a9409840864086b996b89672647287a1408184718541973192a042a08490a980a94098408640608491838173807364539043 box27686_18_gram1588_run32_eq (box27686_18_gram1588_run64_eq))

def box27686_18_gram1588 : Tree 12 := .close 66 0x7680762086b960a996b8a68580738571a980a9409840864086b996b89672647287a1408184718541973192a042a08490a980a940984086406084918381738073645390436472637287a142a1a08140818471547153714371a271765184a021a084903270984043a78173a0738073607287a175a184a1a471a3716371a271327187317031
private theorem box27686_18_gram1588_checked : box27686_18_gram1588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1587_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1588_run (by decide +kernel)

private def box27686_18_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1587_right.bind (run row27686Orientation.signs 32 0x96b8864064536370769296b8864064539672647292a0a9719571a27176514051983121a043906320978342738173807387a184a150a154715371a27198319731403121a03270a9838173a07391439043a072607275a1a471a37163714371a2717031))).map Grid.toRows)
private def box27686_18_gram1589_run0 : Option (Grid 12) := box27686_18_gram1589_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1589_run0_eq : (box27686_18_gram1587_right.bind (run row27686Orientation.signs 32 0x96b8864064536370769296b8864064539672647292a0a9719571a27176514051983121a043906320978342738173807387a184a150a154715371a27198319731403121a03270a9838173a07391439043a072607275a1a471a37163714371a2717031)) = box27686_18_gram1589_run0 := by decide +kernel

private def box27686_18_gram1589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1589_run0.bind (run row27686Orientation.signs 17 0x96b8864064536370769296b8864064539672647292a0a9719571a271765140519831))).map Grid.toRows)
private def box27686_18_gram1589_run32 : Option (Grid 12) := box27686_18_gram1589_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1589_run32_eq : (box27686_18_gram1589_run0.bind (run row27686Orientation.signs 17 0x96b8864064536370769296b8864064539672647292a0a9719571a271765140519831)) = box27686_18_gram1589_run32 := by decide +kernel

private theorem box27686_18_gram1589_run : box27686_18_gram1587_right.bind (run row27686Orientation.signs 49 0x96b8864064536370769296b8864064539672647292a0a9719571a27176514051983121a043906320978342738173807387a184a150a154715371a27198319731403121a03270a9838173a07391439043a072607275a1a471a37163714371a2717031) = box27686_18_gram1589_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b8864064536370769296b8864064539672647292a0a9719571a27176514051983121a043906320978342738173807387a184a150a154715371a27198319731403121a03270a9838173a07391439043a072607275a1a471a37163714371a2717031 box27686_18_gram1589_run0_eq (box27686_18_gram1589_run32_eq)

private def box27686_18_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1589_run32 0 0 3 7 (117981084463339) false).map Grid.toRows)
private def box27686_18_gram1589_left : Option (Grid 12) := box27686_18_gram1589_leftRows.map Grid.ofRows
private theorem box27686_18_gram1589_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1589_run32 0 0 3 7 (117981084463339) false = box27686_18_gram1589_left := by decide +kernel

private def box27686_18_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1589_run32 0 0 3 7 (117981084463339) true).map Grid.toRows)
private def box27686_18_gram1589_right : Option (Grid 12) := box27686_18_gram1589_rightRows.map Grid.ofRows
private theorem box27686_18_gram1589_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1589_run32 0 0 3 7 (117981084463339) true = box27686_18_gram1589_right := by decide +kernel

private def box27686_18_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1589_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586758571762121a086b996b821a761a597838573a653967287a1a27192a021a0637086409830a9838173a073807364537692a0726072a371537170316370))).map Grid.toRows)
private def box27686_18_gram1590_run0 : Option (Grid 12) := box27686_18_gram1590_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1590_run0_eq : (box27686_18_gram1589_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586758571762121a086b996b821a761a597838573a653967287a1a27192a021a0637086409830a9838173a073807364537692a0726072a371537170316370)) = box27686_18_gram1590_run0 := by decide +kernel

private def box27686_18_gram1590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1590_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_18_gram1590_run32 : Option (Grid 12) := box27686_18_gram1590_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1590_run32_eq : (box27686_18_gram1590_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_18_gram1590_run32 := by decide +kernel

private theorem box27686_18_gram1590_run : box27686_18_gram1589_left.bind (run row27686Orientation.signs 35 0x86b996b898b6967586758571762121a086b996b821a761a597838573a653967287a1a27192a021a0637086409830a9838173a073807364537692a0726072a371537170316370) = box27686_18_gram1590_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b6967586758571762121a086b996b821a761a597838573a653967287a1a27192a021a0637086409830a9838173a073807364537692a0726072a371537170316370 box27686_18_gram1590_run0_eq (box27686_18_gram1590_run32_eq)

def box27686_18_gram1590 : Tree 12 := .close 35 0x86b996b898b6967586758571762121a086b996b821a761a597838573a653967287a1a27192a021a0637086409830a9838173a073807364537692a0726072a371537170316370
private theorem box27686_18_gram1590_checked : box27686_18_gram1590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1589_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1590_run (by decide +kernel)

private def box27686_18_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1589_right.bind (run row27686Orientation.signs 32 0x76217680213086b996b821a76175807360437692967264726352615287a152a1a27152719831973192a04390a980327086409830213096b832a74297978384738173a0738073645391439043a0726072a9719871a371637153714371973187317031))).map Grid.toRows)
private def box27686_18_gram1591_run0 : Option (Grid 12) := box27686_18_gram1591_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1591_run0_eq : (box27686_18_gram1589_right.bind (run row27686Orientation.signs 32 0x76217680213086b996b821a76175807360437692967264726352615287a152a1a27152719831973192a04390a980327086409830213096b832a74297978384738173a0738073645391439043a0726072a9719871a371637153714371973187317031)) = box27686_18_gram1591_run0 := by decide +kernel

private def box27686_18_gram1591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1591_run0.bind (run row27686Orientation.signs 17 0x76217680213086b996b821a76175807360437692967264726352615287a152a1a271))).map Grid.toRows)
private def box27686_18_gram1591_run32 : Option (Grid 12) := box27686_18_gram1591_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1591_run32_eq : (box27686_18_gram1591_run0.bind (run row27686Orientation.signs 17 0x76217680213086b996b821a76175807360437692967264726352615287a152a1a271)) = box27686_18_gram1591_run32 := by decide +kernel

private theorem box27686_18_gram1591_run : box27686_18_gram1589_right.bind (run row27686Orientation.signs 49 0x76217680213086b996b821a76175807360437692967264726352615287a152a1a27152719831973192a04390a980327086409830213096b832a74297978384738173a0738073645391439043a0726072a9719871a371637153714371973187317031) = box27686_18_gram1591_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x76217680213086b996b821a76175807360437692967264726352615287a152a1a27152719831973192a04390a980327086409830213096b832a74297978384738173a0738073645391439043a0726072a9719871a371637153714371973187317031 box27686_18_gram1591_run0_eq (box27686_18_gram1591_run32_eq)

def box27686_18_gram1591 : Tree 12 := .close 49 0x76217680213086b996b821a76175807360437692967264726352615287a152a1a27152719831973192a04390a980327086409830213096b832a74297978384738173a0738073645391439043a0726072a9719871a371637153714371973187317031
private theorem box27686_18_gram1591_checked : box27686_18_gram1591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1589_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1591_run (by decide +kernel)

def box27686_18_gram1589 : Tree 12 := .split 49 0x96b8864064536370769296b8864064539672647292a0a9719571a27176514051983121a043906320978342738173807387a184a150a154715371a27198319731403121a03270a9838173a07391439043a072607275a1a471a37163714371a2717031 3 7 (117981084463339) box27686_18_gram1590 box27686_18_gram1591
private theorem box27686_18_gram1589_checked : box27686_18_gram1589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1587_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1589_run box27686_18_gram1589_left_eq box27686_18_gram1589_right_eq box27686_18_gram1590_checked box27686_18_gram1591_checked

def box27686_18_gram1587 : Tree 12 := .split 10 0xa081847387a143909830405154718173507375a1 1 7 (-30927224434637) box27686_18_gram1588 box27686_18_gram1589
private theorem box27686_18_gram1587_checked : box27686_18_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1583_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1587_run box27686_18_gram1587_left_eq box27686_18_gram1587_right_eq box27686_18_gram1588_checked box27686_18_gram1589_checked

def box27686_18_gram1583 : Tree 12 := .split 6 0x2173807332709273a0737031 1 10 (80811193547057) box27686_18_gram1584 box27686_18_gram1587
private theorem box27686_18_gram1583_checked : box27686_18_gram1583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1582_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1583_run box27686_18_gram1583_left_eq box27686_18_gram1583_right_eq box27686_18_gram1584_checked box27686_18_gram1587_checked

private def box27686_18_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1582_right.bind (run row27686Orientation.signs 32 0xb197b781b197b78143902130b18398319731903140314390a9803270b398b19797839183817387a1b78170819831973190314031b78391838173807387a1927382738173a0739871637143713271973187317031))).map Grid.toRows)
private def box27686_18_gram1592_run0 : Option (Grid 12) := box27686_18_gram1592_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1592_run0_eq : (box27686_18_gram1582_right.bind (run row27686Orientation.signs 32 0xb197b781b197b78143902130b18398319731903140314390a9803270b398b19797839183817387a1b78170819831973190314031b78391838173807387a1927382738173a0739871637143713271973187317031)) = box27686_18_gram1592_run0 := by decide +kernel

private def box27686_18_gram1592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1592_run0.bind (run row27686Orientation.signs 10 0xb197b781b197b78143902130b183983197319031))).map Grid.toRows)
private def box27686_18_gram1592_run32 : Option (Grid 12) := box27686_18_gram1592_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1592_run32_eq : (box27686_18_gram1592_run0.bind (run row27686Orientation.signs 10 0xb197b781b197b78143902130b183983197319031)) = box27686_18_gram1592_run32 := by decide +kernel

private theorem box27686_18_gram1592_run : box27686_18_gram1582_right.bind (run row27686Orientation.signs 42 0xb197b781b197b78143902130b18398319731903140314390a9803270b398b19797839183817387a1b78170819831973190314031b78391838173807387a1927382738173a0739871637143713271973187317031) = box27686_18_gram1592_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb197b781b197b78143902130b18398319731903140314390a9803270b398b19797839183817387a1b78170819831973190314031b78391838173807387a1927382738173a0739871637143713271973187317031 box27686_18_gram1592_run0_eq (box27686_18_gram1592_run32_eq)

private def box27686_18_gram1592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1592_run32 0 0 1 10 (80811193547057) false).map Grid.toRows)
private def box27686_18_gram1592_left : Option (Grid 12) := box27686_18_gram1592_leftRows.map Grid.ofRows
private theorem box27686_18_gram1592_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1592_run32 0 0 1 10 (80811193547057) false = box27686_18_gram1592_left := by decide +kernel

private def box27686_18_gram1592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1592_run32 0 0 1 10 (80811193547057) true).map Grid.toRows)
private def box27686_18_gram1592_right : Option (Grid 12) := box27686_18_gram1592_rightRows.map Grid.ofRows
private theorem box27686_18_gram1592_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1592_run32 0 0 1 10 (80811193547057) true = box27686_18_gram1592_right := by decide +kernel

private def box27686_18_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1592_left.bind (run row27686Orientation.signs 12 0x90b8b072b781b281b1979183718370838273817387a182a1))).map Grid.toRows)
private def box27686_18_gram1593_run0 : Option (Grid 12) := box27686_18_gram1593_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1593_run0_eq : (box27686_18_gram1592_left.bind (run row27686Orientation.signs 12 0x90b8b072b781b281b1979183718370838273817387a182a1)) = box27686_18_gram1593_run0 := by decide +kernel

private theorem box27686_18_gram1593_run : box27686_18_gram1592_left.bind (run row27686Orientation.signs 12 0x90b8b072b781b281b1979183718370838273817387a182a1) = box27686_18_gram1593_run0 :=
  box27686_18_gram1593_run0_eq

def box27686_18_gram1593 : Tree 12 := .close 12 0x90b8b072b781b281b1979183718370838273817387a182a1
private theorem box27686_18_gram1593_checked : box27686_18_gram1593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1592_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1593_run (by decide +kernel)

private def box27686_18_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1592_right.bind (run row27686Orientation.signs 32 0x861086b996b797b6617380736043b79276929672647263726072b781b2817081637182719831973192a04390a980327076b94297b19797838173645391439043b79276929672637287a1b781a0817081a97154715371a271765198319731403192a0a980213043a732a7b197978391838173a073807387a175a1b781a081a971a471a371a271))).map Grid.toRows)
private def box27686_18_gram1594_run0 : Option (Grid 12) := box27686_18_gram1594_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1594_run0_eq : (box27686_18_gram1592_right.bind (run row27686Orientation.signs 32 0x861086b996b797b6617380736043b79276929672647263726072b781b2817081637182719831973192a04390a980327076b94297b19797838173645391439043b79276929672637287a1b781a0817081a97154715371a271765198319731403192a0a980213043a732a7b197978391838173a073807387a175a1b781a081a971a471a371a271)) = box27686_18_gram1594_run0 := by decide +kernel

private def box27686_18_gram1594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1594_run0.bind (run row27686Orientation.signs 32 0x861086b996b797b6617380736043b79276929672647263726072b781b2817081637182719831973192a04390a980327076b94297b19797838173645391439043b79276929672))).map Grid.toRows)
private def box27686_18_gram1594_run32 : Option (Grid 12) := box27686_18_gram1594_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1594_run32_eq : (box27686_18_gram1594_run0.bind (run row27686Orientation.signs 32 0x861086b996b797b6617380736043b79276929672647263726072b781b2817081637182719831973192a04390a980327076b94297b19797838173645391439043b79276929672)) = box27686_18_gram1594_run32 := by decide +kernel

private def box27686_18_gram1594_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1594_run32.bind (run row27686Orientation.signs 3 0x861086b996b7))).map Grid.toRows)
private def box27686_18_gram1594_run64 : Option (Grid 12) := box27686_18_gram1594_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1594_run64_eq : (box27686_18_gram1594_run32.bind (run row27686Orientation.signs 3 0x861086b996b7)) = box27686_18_gram1594_run64 := by decide +kernel

private theorem box27686_18_gram1594_run : box27686_18_gram1592_right.bind (run row27686Orientation.signs 67 0x861086b996b797b6617380736043b79276929672647263726072b781b2817081637182719831973192a04390a980327076b94297b19797838173645391439043b79276929672637287a1b781a0817081a97154715371a271765198319731403192a0a980213043a732a7b197978391838173a073807387a175a1b781a081a971a471a371a271) = box27686_18_gram1594_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x861086b996b797b6617380736043b79276929672647263726072b781b2817081637182719831973192a04390a980327076b94297b19797838173645391439043b79276929672637287a1b781a0817081a97154715371a271765198319731403192a0a980213043a732a7b197978391838173a073807387a175a1b781a081a971a471a371a271 box27686_18_gram1594_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x861086b996b797b6617380736043b79276929672647263726072b781b2817081637182719831973192a04390a980327076b94297b19797838173645391439043b79276929672 box27686_18_gram1594_run32_eq (box27686_18_gram1594_run64_eq))

def box27686_18_gram1594 : Tree 12 := .close 67 0x861086b996b797b6617380736043b79276929672647263726072b781b2817081637182719831973192a04390a980327076b94297b19797838173645391439043b79276929672637287a1b781a0817081a97154715371a271765198319731403192a0a980213043a732a7b197978391838173a073807387a175a1b781a081a971a471a371a271
private theorem box27686_18_gram1594_checked : box27686_18_gram1594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1592_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1594_run (by decide +kernel)

def box27686_18_gram1592 : Tree 12 := .split 42 0xb197b781b197b78143902130b18398319731903140314390a9803270b398b19797839183817387a1b78170819831973190314031b78391838173807387a1927382738173a0739871637143713271973187317031 1 10 (80811193547057) box27686_18_gram1593 box27686_18_gram1594
private theorem box27686_18_gram1592_checked : box27686_18_gram1592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1582_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1592_run box27686_18_gram1592_left_eq box27686_18_gram1592_right_eq box27686_18_gram1593_checked box27686_18_gram1594_checked

def box27686_18_gram1582 : Tree 12 := .split 6 0x87a1a27391435043a3714371 3 7 (123935513782741) box27686_18_gram1583 box27686_18_gram1592
private theorem box27686_18_gram1582_checked : box27686_18_gram1582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1578_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1582_run box27686_18_gram1582_left_eq box27686_18_gram1582_right_eq box27686_18_gram1583_checked box27686_18_gram1592_checked

def box27686_18_gram1578 : Tree 12 := .split 0 0x0 1 7 (-38537042007360) box27686_18_gram1579 box27686_18_gram1582
theorem box27686_18_gram1578_checked : box27686_18_gram1578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1577_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1578_run box27686_18_gram1578_left_eq box27686_18_gram1578_right_eq box27686_18_gram1579_checked box27686_18_gram1582_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
