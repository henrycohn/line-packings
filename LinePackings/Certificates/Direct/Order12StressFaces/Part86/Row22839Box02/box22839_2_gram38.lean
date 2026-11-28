module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.Bounds

/-! # Gram checks for row 22839 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_2_gram38_run : box22839_2_gram16_right.bind (run row22839Orientation.signs 0 0x0) = box22839_2_gram16_right :=
  run_from_zero row22839Orientation.signs 0 box22839_2_gram16_right

private def box22839_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram16_right 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box22839_2_gram38_left : Option (Grid 12) := box22839_2_gram38_leftRows.map Grid.ofRows
private theorem box22839_2_gram38_left_eq : splitChild? row22839Orientation.signs box22839_2_gram16_right 0 0 0 5 (161737369898638) false = box22839_2_gram38_left := by decide +kernel

private def box22839_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram16_right 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box22839_2_gram38_right : Option (Grid 12) := box22839_2_gram38_rightRows.map Grid.ofRows
private theorem box22839_2_gram38_right_eq : splitChild? row22839Orientation.signs box22839_2_gram16_right 0 0 0 5 (161737369898638) true = box22839_2_gram38_right := by decide +kernel

private def box22839_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram38_left.bind (run row22839Orientation.signs 32 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a0989853b05261429532853254328271b2614251a0514051a54192314321502164902150954021305420532053103210a198a154a57398536052614273514251405195415021649043902150954065402130542053103210a39891436052405143215021649021506540213054203210805361524251805140515021215065405310))).map Grid.toRows)
private def box22839_2_gram39_run0 : Option (Grid 12) := box22839_2_gram39_run0Rows.map Grid.ofRows
private theorem box22839_2_gram39_run0_eq : (box22839_2_gram38_left.bind (run row22839Orientation.signs 32 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a0989853b05261429532853254328271b2614251a0514051a54192314321502164902150954021305420532053103210a198a154a57398536052614273514251405195415021649043902150954065402130542053103210a39891436052405143215021649021506540213054203210805361524251805140515021215065405310)) = box22839_2_gram39_run0 := by decide +kernel

private def box22839_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram39_run0.bind (run row22839Orientation.signs 32 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a0989853b05261429532853254328271b2614251a0514051a54192314321502164902150954021305420532053103210a198a154a573985360526142735142514051))).map Grid.toRows)
private def box22839_2_gram39_run32 : Option (Grid 12) := box22839_2_gram39_run32Rows.map Grid.ofRows
private theorem box22839_2_gram39_run32_eq : (box22839_2_gram39_run0.bind (run row22839Orientation.signs 32 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a0989853b05261429532853254328271b2614251a0514051a54192314321502164902150954021305420532053103210a198a154a573985360526142735142514051)) = box22839_2_gram39_run32 := by decide +kernel

private def box22839_2_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram39_run32.bind (run row22839Orientation.signs 16 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a098))).map Grid.toRows)
private def box22839_2_gram39_run64 : Option (Grid 12) := box22839_2_gram39_run64Rows.map Grid.ofRows
private theorem box22839_2_gram39_run64_eq : (box22839_2_gram39_run32.bind (run row22839Orientation.signs 16 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a098)) = box22839_2_gram39_run64 := by decide +kernel

private theorem box22839_2_gram39_run : box22839_2_gram38_left.bind (run row22839Orientation.signs 80 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a0989853b05261429532853254328271b2614251a0514051a54192314321502164902150954021305420532053103210a198a154a57398536052614273514251405195415021649043902150954065402130542053103210a39891436052405143215021649021506540213054203210805361524251805140515021215065405310) = box22839_2_gram39_run64 :=
  run_from_eq row22839Orientation.signs 32 48 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a0989853b05261429532853254328271b2614251a0514051a54192314321502164902150954021305420532053103210a198a154a57398536052614273514251405195415021649043902150954065402130542053103210a39891436052405143215021649021506540213054203210805361524251805140515021215065405310 box22839_2_gram39_run0_eq (run_from_eq row22839Orientation.signs 32 16 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a0989853b05261429532853254328271b2614251a0514051a54192314321502164902150954021305420532053103210a198a154a573985360526142735142514051 box22839_2_gram39_run32_eq (box22839_2_gram39_run64_eq))

def box22839_2_gram39 : Tree 12 := .close 80 0x60b5b0a4a054b0525432b261405143215021b46021502130532053103210a0989853b05261429532853254328271b2614251a0514051a54192314321502164902150954021305420532053103210a198a154a57398536052614273514251405195415021649043902150954065402130542053103210a39891436052405143215021649021506540213054203210805361524251805140515021215065405310
private theorem box22839_2_gram39_checked : box22839_2_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram39_run (by decide +kernel)

private def box22839_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram38_right.bind (run row22839Orientation.signs 2 0x43755310))).map Grid.toRows)
private def box22839_2_gram40_run0 : Option (Grid 12) := box22839_2_gram40_run0Rows.map Grid.ofRows
private theorem box22839_2_gram40_run0_eq : (box22839_2_gram38_right.bind (run row22839Orientation.signs 2 0x43755310)) = box22839_2_gram40_run0 := by decide +kernel

private theorem box22839_2_gram40_run : box22839_2_gram38_right.bind (run row22839Orientation.signs 2 0x43755310) = box22839_2_gram40_run0 :=
  box22839_2_gram40_run0_eq

private def box22839_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram40_run0 0 0 4 5 (181844881671515) false).map Grid.toRows)
private def box22839_2_gram40_left : Option (Grid 12) := box22839_2_gram40_leftRows.map Grid.ofRows
private theorem box22839_2_gram40_left_eq : splitChild? row22839Orientation.signs box22839_2_gram40_run0 0 0 4 5 (181844881671515) false = box22839_2_gram40_left := by decide +kernel

private def box22839_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram40_run0 0 0 4 5 (181844881671515) true).map Grid.toRows)
private def box22839_2_gram40_right : Option (Grid 12) := box22839_2_gram40_rightRows.map Grid.ofRows
private theorem box22839_2_gram40_right_eq : splitChild? row22839Orientation.signs box22839_2_gram40_run0 0 0 4 5 (181844881671515) true = box22839_2_gram40_right := by decide +kernel

private def box22839_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram40_left.bind (run row22839Orientation.signs 13 0x60429541649032404253914360424390a154425343514051a541))).map Grid.toRows)
private def box22839_2_gram41_run0 : Option (Grid 12) := box22839_2_gram41_run0Rows.map Grid.ofRows
private theorem box22839_2_gram41_run0_eq : (box22839_2_gram40_left.bind (run row22839Orientation.signs 13 0x60429541649032404253914360424390a154425343514051a541)) = box22839_2_gram41_run0 := by decide +kernel

private theorem box22839_2_gram41_run : box22839_2_gram40_left.bind (run row22839Orientation.signs 13 0x60429541649032404253914360424390a154425343514051a541) = box22839_2_gram41_run0 :=
  box22839_2_gram41_run0_eq

private def box22839_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram41_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22839_2_gram41_left : Option (Grid 12) := box22839_2_gram41_leftRows.map Grid.ofRows
private theorem box22839_2_gram41_left_eq : splitChild? row22839Orientation.signs box22839_2_gram41_run0 0 0 0 5 (183316780378975) false = box22839_2_gram41_left := by decide +kernel

private def box22839_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram41_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22839_2_gram41_right : Option (Grid 12) := box22839_2_gram41_rightRows.map Grid.ofRows
private theorem box22839_2_gram41_right_eq : splitChild? row22839Orientation.signs box22839_2_gram41_run0 0 0 0 5 (183316780378975) true = box22839_2_gram41_right := by decide +kernel

private def box22839_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram41_left.bind (run row22839Orientation.signs 32 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781a7416541a640a398a098a5b685a480a4a154a0546193a64063408430a5b6847571946593a5906490a6406340a08398539753614260427532857195416490a398a09571949754a3546193809398539753425391436042954164904390324021303210a59898534253954391436352604275327351435140518531215065405310))).map Grid.toRows)
private def box22839_2_gram42_run0 : Option (Grid 12) := box22839_2_gram42_run0Rows.map Grid.ofRows
private theorem box22839_2_gram42_run0_eq : (box22839_2_gram41_left.bind (run row22839Orientation.signs 32 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781a7416541a640a398a098a5b685a480a4a154a0546193a64063408430a5b6847571946593a5906490a6406340a08398539753614260427532857195416490a398a09571949754a3546193809398539753425391436042954164904390324021303210a59898534253954391436352604275327351435140518531215065405310)) = box22839_2_gram42_run0 := by decide +kernel

private def box22839_2_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram42_run0.bind (run row22839Orientation.signs 32 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781a7416541a640a398a098a5b685a480a4a154a0546193a64063408430a5b6847571946593a5906490a6406340a08398539753614260427532857195416490a398))).map Grid.toRows)
private def box22839_2_gram42_run32 : Option (Grid 12) := box22839_2_gram42_run32Rows.map Grid.ofRows
private theorem box22839_2_gram42_run32_eq : (box22839_2_gram42_run0.bind (run row22839Orientation.signs 32 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781a7416541a640a398a098a5b685a480a4a154a0546193a64063408430a5b6847571946593a5906490a6406340a08398539753614260427532857195416490a398)) = box22839_2_gram42_run32 := by decide +kernel

private def box22839_2_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram42_run32.bind (run row22839Orientation.signs 14 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781))).map Grid.toRows)
private def box22839_2_gram42_run64 : Option (Grid 12) := box22839_2_gram42_run64Rows.map Grid.ofRows
private theorem box22839_2_gram42_run64_eq : (box22839_2_gram42_run32.bind (run row22839Orientation.signs 14 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781)) = box22839_2_gram42_run64 := by decide +kernel

private theorem box22839_2_gram42_run : box22839_2_gram41_left.bind (run row22839Orientation.signs 78 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781a7416541a640a398a098a5b685a480a4a154a0546193a64063408430a5b6847571946593a5906490a6406340a08398539753614260427532857195416490a398a09571949754a3546193809398539753425391436042954164904390324021303210a59898534253954391436352604275327351435140518531215065405310) = box22839_2_gram42_run64 :=
  run_from_eq row22839Orientation.signs 32 46 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781a7416541a640a398a098a5b685a480a4a154a0546193a64063408430a5b6847571946593a5906490a6406340a08398539753614260427532857195416490a398a09571949754a3546193809398539753425391436042954164904390324021303210a59898534253954391436352604275327351435140518531215065405310 box22839_2_gram42_run0_eq (run_from_eq row22839Orientation.signs 32 14 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781a7416541a640a398a098a5b685a480a4a154a0546193a64063408430a5b6847571946593a5906490a6406340a08398539753614260427532857195416490a398 box22839_2_gram42_run32_eq (box22839_2_gram42_run64_eq))

def box22839_2_gram42 : Tree 12 := .close 78 0xa6b5a54165416150a64065baa198a098a5b6a6b580a4a5739853a781a7416541a640a398a098a5b685a480a4a154a0546193a64063408430a5b6847571946593a5906490a6406340a08398539753614260427532857195416490a398a09571949754a3546193809398539753425391436042954164904390324021303210a59898534253954391436352604275327351435140518531215065405310
private theorem box22839_2_gram42_checked : box22839_2_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram42_run (by decide +kernel)

private def box22839_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram41_right.bind (run row22839Orientation.signs 32 0x64a06490a098a6b5a09565938093985395439043634260424351a5419541534154314031649043906340324085a9a598a198409398534253954391439043435140515310))).map Grid.toRows)
private def box22839_2_gram43_run0 : Option (Grid 12) := box22839_2_gram43_run0Rows.map Grid.ofRows
private theorem box22839_2_gram43_run0_eq : (box22839_2_gram41_right.bind (run row22839Orientation.signs 32 0x64a06490a098a6b5a09565938093985395439043634260424351a5419541534154314031649043906340324085a9a598a198409398534253954391439043435140515310)) = box22839_2_gram43_run0 := by decide +kernel

private def box22839_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram43_run0.bind (run row22839Orientation.signs 2 0x64a06490))).map Grid.toRows)
private def box22839_2_gram43_run32 : Option (Grid 12) := box22839_2_gram43_run32Rows.map Grid.ofRows
private theorem box22839_2_gram43_run32_eq : (box22839_2_gram43_run0.bind (run row22839Orientation.signs 2 0x64a06490)) = box22839_2_gram43_run32 := by decide +kernel

private theorem box22839_2_gram43_run : box22839_2_gram41_right.bind (run row22839Orientation.signs 34 0x64a06490a098a6b5a09565938093985395439043634260424351a5419541534154314031649043906340324085a9a598a198409398534253954391439043435140515310) = box22839_2_gram43_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x64a06490a098a6b5a09565938093985395439043634260424351a5419541534154314031649043906340324085a9a598a198409398534253954391439043435140515310 box22839_2_gram43_run0_eq (box22839_2_gram43_run32_eq)

def box22839_2_gram43 : Tree 12 := .close 34 0x64a06490a098a6b5a09565938093985395439043634260424351a5419541534154314031649043906340324085a9a598a198409398534253954391439043435140515310
private theorem box22839_2_gram43_checked : box22839_2_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box22839_2_gram43_run (by decide +kernel)

def box22839_2_gram41 : Tree 12 := .split 13 0x60429541649032404253914360424390a154425343514051a541 0 5 (183316780378975) box22839_2_gram42 box22839_2_gram43
private theorem box22839_2_gram41_checked : box22839_2_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box22839_2_gram41_run box22839_2_gram41_left_eq box22839_2_gram41_right_eq box22839_2_gram42_checked box22839_2_gram43_checked

private def box22839_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram40_right.bind (run row22839Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22839_2_gram44_run0 : Option (Grid 12) := box22839_2_gram44_run0Rows.map Grid.ofRows
private theorem box22839_2_gram44_run0_eq : (box22839_2_gram40_right.bind (run row22839Orientation.signs 1 0x5042)) = box22839_2_gram44_run0 := by decide +kernel

private theorem box22839_2_gram44_run : box22839_2_gram40_right.bind (run row22839Orientation.signs 1 0x5042) = box22839_2_gram44_run0 :=
  box22839_2_gram44_run0_eq

def box22839_2_gram44 : Tree 12 := .close 1 0x5042
private theorem box22839_2_gram44_checked : box22839_2_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box22839_2_gram44_run (by decide +kernel)

def box22839_2_gram40 : Tree 12 := .split 2 0x43755310 4 5 (181844881671515) box22839_2_gram41 box22839_2_gram44
private theorem box22839_2_gram40_checked : box22839_2_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram40_run box22839_2_gram40_left_eq box22839_2_gram40_right_eq box22839_2_gram41_checked box22839_2_gram44_checked

def box22839_2_gram38 : Tree 12 := .split 0 0x0 0 5 (161737369898638) box22839_2_gram39 box22839_2_gram40
theorem box22839_2_gram38_checked : box22839_2_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram38_run box22839_2_gram38_left_eq box22839_2_gram38_right_eq box22839_2_gram39_checked box22839_2_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
