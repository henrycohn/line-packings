module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.Bounds

/-! # Gram checks for row 13175 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13175_15_gram4_run : box13175_15_gram3_left.bind (run row13175Orientation.signs 0 0x0) = box13175_15_gram3_left :=
  run_from_zero row13175Orientation.signs 0 box13175_15_gram3_left

private def box13175_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram3_left 0 0 4 7 (-84154388221791) false).map Grid.toRows)
private def box13175_15_gram4_left : Option (Grid 12) := box13175_15_gram4_leftRows.map Grid.ofRows
private theorem box13175_15_gram4_left_eq : splitChild? row13175Orientation.signs box13175_15_gram3_left 0 0 4 7 (-84154388221791) false = box13175_15_gram4_left := by decide +kernel

private def box13175_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram3_left 0 0 4 7 (-84154388221791) true).map Grid.toRows)
private def box13175_15_gram4_right : Option (Grid 12) := box13175_15_gram4_rightRows.map Grid.ofRows
private theorem box13175_15_gram4_right_eq : splitChild? row13175Orientation.signs box13175_15_gram3_left 0 0 4 7 (-84154388221791) true = box13175_15_gram4_right := by decide +kernel

private def box13175_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram4_left.bind (run row13175Orientation.signs 3 0xb054705454b7))).map Grid.toRows)
private def box13175_15_gram5_run0 : Option (Grid 12) := box13175_15_gram5_run0Rows.map Grid.ofRows
private theorem box13175_15_gram5_run0_eq : (box13175_15_gram4_left.bind (run row13175Orientation.signs 3 0xb054705454b7)) = box13175_15_gram5_run0 := by decide +kernel

private theorem box13175_15_gram5_run : box13175_15_gram4_left.bind (run row13175Orientation.signs 3 0xb054705454b7) = box13175_15_gram5_run0 :=
  box13175_15_gram5_run0_eq

private def box13175_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram5_run0 0 0 3 4 (49462201062340) false).map Grid.toRows)
private def box13175_15_gram5_left : Option (Grid 12) := box13175_15_gram5_leftRows.map Grid.ofRows
private theorem box13175_15_gram5_left_eq : splitChild? row13175Orientation.signs box13175_15_gram5_run0 0 0 3 4 (49462201062340) false = box13175_15_gram5_left := by decide +kernel

private def box13175_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram5_run0 0 0 3 4 (49462201062340) true).map Grid.toRows)
private def box13175_15_gram5_right : Option (Grid 12) := box13175_15_gram5_rightRows.map Grid.ofRows
private theorem box13175_15_gram5_right_eq : splitChild? row13175Orientation.signs box13175_15_gram5_run0 0 0 3 4 (49462201062340) true = box13175_15_gram5_right := by decide +kernel

private def box13175_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram5_left.bind (run row13175Orientation.signs 4 0x9041705491434031))).map Grid.toRows)
private def box13175_15_gram6_run0 : Option (Grid 12) := box13175_15_gram6_run0Rows.map Grid.ofRows
private theorem box13175_15_gram6_run0_eq : (box13175_15_gram5_left.bind (run row13175Orientation.signs 4 0x9041705491434031)) = box13175_15_gram6_run0 := by decide +kernel

private theorem box13175_15_gram6_run : box13175_15_gram5_left.bind (run row13175Orientation.signs 4 0x9041705491434031) = box13175_15_gram6_run0 :=
  box13175_15_gram6_run0_eq

private def box13175_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram6_run0 0 0 4 7 (-102590320957361) false).map Grid.toRows)
private def box13175_15_gram6_left : Option (Grid 12) := box13175_15_gram6_leftRows.map Grid.ofRows
private theorem box13175_15_gram6_left_eq : splitChild? row13175Orientation.signs box13175_15_gram6_run0 0 0 4 7 (-102590320957361) false = box13175_15_gram6_left := by decide +kernel

private def box13175_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram6_run0 0 0 4 7 (-102590320957361) true).map Grid.toRows)
private def box13175_15_gram6_right : Option (Grid 12) := box13175_15_gram6_rightRows.map Grid.ofRows
private theorem box13175_15_gram6_right_eq : splitChild? row13175Orientation.signs box13175_15_gram6_run0 0 0 4 7 (-102590320957361) true = box13175_15_gram6_right := by decide +kernel

private def box13175_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram6_left.bind (run row13175Orientation.signs 32 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875a3b4a1b451b4ba74b1838753b943974381439043704390529271217093b854b7b3a792a674b5b8758475a3b495a4ba74a9745374b17451748753b943974391437043504393b8a5b754b7b3a774b5a9b754b774b5a3b4ba745374b9439743213093b854b7b3a774b59754a354b943954393b8a5b754b7b3a7a3b4ba74b3745374))).map Grid.toRows)
private def box13175_15_gram7_run0 : Option (Grid 12) := box13175_15_gram7_run0Rows.map Grid.ofRows
private theorem box13175_15_gram7_run0_eq : (box13175_15_gram6_left.bind (run row13175Orientation.signs 32 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875a3b4a1b451b4ba74b1838753b943974381439043704390529271217093b854b7b3a792a674b5b8758475a3b495a4ba74a9745374b17451748753b943974391437043504393b8a5b754b7b3a774b5a9b754b774b5a3b4ba745374b9439743213093b854b7b3a774b59754a354b943954393b8a5b754b7b3a7a3b4ba74b3745374)) = box13175_15_gram7_run0 := by decide +kernel

private def box13175_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram7_run0.bind (run row13175Orientation.signs 32 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875a3b4a1b451b4ba74b1838753b943974381439043704390529271217093b854b7b3a792a674b5b8758475a3b495a4ba74a9745374b17451748753b94397439143))).map Grid.toRows)
private def box13175_15_gram7_run32 : Option (Grid 12) := box13175_15_gram7_run32Rows.map Grid.ofRows
private theorem box13175_15_gram7_run32_eq : (box13175_15_gram7_run0.bind (run row13175Orientation.signs 32 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875a3b4a1b451b4ba74b1838753b943974381439043704390529271217093b854b7b3a792a674b5b8758475a3b495a4ba74a9745374b17451748753b94397439143)) = box13175_15_gram7_run32 := by decide +kernel

private def box13175_15_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram7_run32.bind (run row13175Orientation.signs 25 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875))).map Grid.toRows)
private def box13175_15_gram7_run64 : Option (Grid 12) := box13175_15_gram7_run64Rows.map Grid.ofRows
private theorem box13175_15_gram7_run64_eq : (box13175_15_gram7_run32.bind (run row13175Orientation.signs 25 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875)) = box13175_15_gram7_run64 := by decide +kernel

private theorem box13175_15_gram7_run : box13175_15_gram6_left.bind (run row13175Orientation.signs 89 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875a3b4a1b451b4ba74b1838753b943974381439043704390529271217093b854b7b3a792a674b5b8758475a3b495a4ba74a9745374b17451748753b943974391437043504393b8a5b754b7b3a774b5a9b754b774b5a3b4ba745374b9439743213093b854b7b3a774b59754a354b943954393b8a5b754b7b3a7a3b4ba74b3745374) = box13175_15_gram7_run64 :=
  run_from_eq row13175Orientation.signs 32 57 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875a3b4a1b451b4ba74b1838753b943974381439043704390529271217093b854b7b3a792a674b5b8758475a3b495a4ba74a9745374b17451748753b943974391437043504393b8a5b754b7b3a774b5a9b754b774b5a3b4ba745374b9439743213093b854b7b3a774b59754a354b943954393b8a5b754b7b3a7a3b4ba74b3745374 box13175_15_gram7_run0_eq (run_from_eq row13175Orientation.signs 32 25 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875a3b4a1b451b4ba74b1838753b943974381439043704390529271217093b854b7b3a792a674b5b8758475a3b495a4ba74a9745374b17451748753b94397439143 box13175_15_gram7_run32_eq (box13175_15_gram7_run64_eq))

def box13175_15_gram7 : Tree 12 := .close 89 0x312032b5b2a521a5b29792a6a296a1b451b4ba74a9745374b254b1839743a25142519270217093b8a5b754b7b3a774b5b875a3b4a1b451b4ba74b1838753b943974381439043704390529271217093b854b7b3a792a674b5b8758475a3b495a4ba74a9745374b17451748753b943974391437043504393b8a5b754b7b3a774b5a9b754b774b5a3b4ba745374b9439743213093b854b7b3a774b59754a354b943954393b8a5b754b7b3a7a3b4ba74b3745374
private theorem box13175_15_gram7_checked : box13175_15_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box13175_15_gram7_run (by decide +kernel)

private def box13175_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram6_right.bind (run row13175Orientation.signs 24 0x93b8b94393b8b3a7b875a3548753b94393b853b8b3a7b8755174a35451738753b94393b8a5b754b797b4ba74b3745374))).map Grid.toRows)
private def box13175_15_gram8_run0 : Option (Grid 12) := box13175_15_gram8_run0Rows.map Grid.ofRows
private theorem box13175_15_gram8_run0_eq : (box13175_15_gram6_right.bind (run row13175Orientation.signs 24 0x93b8b94393b8b3a7b875a3548753b94393b853b8b3a7b8755174a35451738753b94393b8a5b754b797b4ba74b3745374)) = box13175_15_gram8_run0 := by decide +kernel

private theorem box13175_15_gram8_run : box13175_15_gram6_right.bind (run row13175Orientation.signs 24 0x93b8b94393b8b3a7b875a3548753b94393b853b8b3a7b8755174a35451738753b94393b8a5b754b797b4ba74b3745374) = box13175_15_gram8_run0 :=
  box13175_15_gram8_run0_eq

private def box13175_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram8_run0 0 0 3 4 (39669286507971) false).map Grid.toRows)
private def box13175_15_gram8_left : Option (Grid 12) := box13175_15_gram8_leftRows.map Grid.ofRows
private theorem box13175_15_gram8_left_eq : splitChild? row13175Orientation.signs box13175_15_gram8_run0 0 0 3 4 (39669286507971) false = box13175_15_gram8_left := by decide +kernel

private def box13175_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram8_run0 0 0 3 4 (39669286507971) true).map Grid.toRows)
private def box13175_15_gram8_right : Option (Grid 12) := box13175_15_gram8_rightRows.map Grid.ofRows
private theorem box13175_15_gram8_right_eq : splitChild? row13175Orientation.signs box13175_15_gram8_run0 0 0 3 4 (39669286507971) true = box13175_15_gram8_right := by decide +kernel

private def box13175_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram8_left.bind (run row13175Orientation.signs 32 0xa092a962a052a2512130a9b792a6a2963254a0544293a973a25197809270324092a642a5a985a3543254a15442934093a873875390438043504351a29052321093b853b892a642a6a296a9859785b875a35484b3a8738753b943974395435043a2519270217093b897855374a354a154b9439743954371435143904370434031))).map Grid.toRows)
private def box13175_15_gram9_run0 : Option (Grid 12) := box13175_15_gram9_run0Rows.map Grid.ofRows
private theorem box13175_15_gram9_run0_eq : (box13175_15_gram8_left.bind (run row13175Orientation.signs 32 0xa092a962a052a2512130a9b792a6a2963254a0544293a973a25197809270324092a642a5a985a3543254a15442934093a873875390438043504351a29052321093b853b892a642a6a296a9859785b875a35484b3a8738753b943974395435043a2519270217093b897855374a354a154b9439743954371435143904370434031)) = box13175_15_gram9_run0 := by decide +kernel

private def box13175_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram9_run0.bind (run row13175Orientation.signs 32 0xa092a962a052a2512130a9b792a6a2963254a0544293a973a25197809270324092a642a5a985a3543254a15442934093a873875390438043504351a290523210))).map Grid.toRows)
private def box13175_15_gram9_run32 : Option (Grid 12) := box13175_15_gram9_run32Rows.map Grid.ofRows
private theorem box13175_15_gram9_run32_eq : (box13175_15_gram9_run0.bind (run row13175Orientation.signs 32 0xa092a962a052a2512130a9b792a6a2963254a0544293a973a25197809270324092a642a5a985a3543254a15442934093a873875390438043504351a290523210)) = box13175_15_gram9_run32 := by decide +kernel

private theorem box13175_15_gram9_run : box13175_15_gram8_left.bind (run row13175Orientation.signs 64 0xa092a962a052a2512130a9b792a6a2963254a0544293a973a25197809270324092a642a5a985a3543254a15442934093a873875390438043504351a29052321093b853b892a642a6a296a9859785b875a35484b3a8738753b943974395435043a2519270217093b897855374a354a154b9439743954371435143904370434031) = box13175_15_gram9_run32 :=
  run_from_eq row13175Orientation.signs 32 32 0xa092a962a052a2512130a9b792a6a2963254a0544293a973a25197809270324092a642a5a985a3543254a15442934093a873875390438043504351a29052321093b853b892a642a6a296a9859785b875a35484b3a8738753b943974395435043a2519270217093b897855374a354a154b9439743954371435143904370434031 box13175_15_gram9_run0_eq (box13175_15_gram9_run32_eq)

def box13175_15_gram9 : Tree 12 := .close 64 0xa092a962a052a2512130a9b792a6a2963254a0544293a973a25197809270324092a642a5a985a3543254a15442934093a873875390438043504351a29052321093b853b892a642a6a296a9859785b875a35484b3a8738753b943974395435043a2519270217093b897855374a354a154b9439743954371435143904370434031
private theorem box13175_15_gram9_checked : box13175_15_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box13175_15_gram9_run (by decide +kernel)

private def box13175_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram8_right.bind (run row13175Orientation.signs 24 0xa072a052a251a521a296a974a15497435143504392702170a94093b853745174a054b943974371439043704350434031))).map Grid.toRows)
private def box13175_15_gram10_run0 : Option (Grid 12) := box13175_15_gram10_run0Rows.map Grid.ofRows
private theorem box13175_15_gram10_run0_eq : (box13175_15_gram8_right.bind (run row13175Orientation.signs 24 0xa072a052a251a521a296a974a15497435143504392702170a94093b853745174a054b943974371439043704350434031)) = box13175_15_gram10_run0 := by decide +kernel

private theorem box13175_15_gram10_run : box13175_15_gram8_right.bind (run row13175Orientation.signs 24 0xa072a052a251a521a296a974a15497435143504392702170a94093b853745174a054b943974371439043704350434031) = box13175_15_gram10_run0 :=
  box13175_15_gram10_run0_eq

def box13175_15_gram10 : Tree 12 := .close 24 0xa072a052a251a521a296a974a15497435143504392702170a94093b853745174a054b943974371439043704350434031
private theorem box13175_15_gram10_checked : box13175_15_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box13175_15_gram10_run (by decide +kernel)

def box13175_15_gram8 : Tree 12 := .split 24 0x93b8b94393b8b3a7b875a3548753b94393b853b8b3a7b8755174a35451738753b94393b8a5b754b797b4ba74b3745374 3 4 (39669286507971) box13175_15_gram9 box13175_15_gram10
private theorem box13175_15_gram8_checked : box13175_15_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box13175_15_gram8_run box13175_15_gram8_left_eq box13175_15_gram8_right_eq box13175_15_gram9_checked box13175_15_gram10_checked

def box13175_15_gram6 : Tree 12 := .split 4 0x9041705491434031 4 7 (-102590320957361) box13175_15_gram7 box13175_15_gram8
private theorem box13175_15_gram6_checked : box13175_15_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box13175_15_gram6_run box13175_15_gram6_left_eq box13175_15_gram6_right_eq box13175_15_gram7_checked box13175_15_gram8_checked

private def box13175_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram5_right.bind (run row13175Orientation.signs 16 0xa94051404210a0549043213093b832709340534090b8b0437043504390414031))).map Grid.toRows)
private def box13175_15_gram11_run0 : Option (Grid 12) := box13175_15_gram11_run0Rows.map Grid.ofRows
private theorem box13175_15_gram11_run0_eq : (box13175_15_gram5_right.bind (run row13175Orientation.signs 16 0xa94051404210a0549043213093b832709340534090b8b0437043504390414031)) = box13175_15_gram11_run0 := by decide +kernel

private theorem box13175_15_gram11_run : box13175_15_gram5_right.bind (run row13175Orientation.signs 16 0xa94051404210a0549043213093b832709340534090b8b0437043504390414031) = box13175_15_gram11_run0 :=
  box13175_15_gram11_run0_eq

private def box13175_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram11_run0 0 0 4 7 (-102590320957361) false).map Grid.toRows)
private def box13175_15_gram11_left : Option (Grid 12) := box13175_15_gram11_leftRows.map Grid.ofRows
private theorem box13175_15_gram11_left_eq : splitChild? row13175Orientation.signs box13175_15_gram11_run0 0 0 4 7 (-102590320957361) false = box13175_15_gram11_left := by decide +kernel

private def box13175_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram11_run0 0 0 4 7 (-102590320957361) true).map Grid.toRows)
private def box13175_15_gram11_right : Option (Grid 12) := box13175_15_gram11_rightRows.map Grid.ofRows
private theorem box13175_15_gram11_right_eq : splitChild? row13175Orientation.signs box13175_15_gram11_run0 0 0 4 7 (-102590320957361) true = box13175_15_gram11_right := by decide +kernel

private def box13175_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram11_left.bind (run row13175Orientation.signs 32 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74a974a37453745174a0549743914351435043927132402130421093b8a5b754b7b3a792a674b551b4b9a497a4ba74a974a3745374b18397439143814332402130421093b8a9b754b7b3a774b5a3b4b9a4ba74a37432402130a9b754b7b3a774b542a5b9a4a374a35484b39743324093b8a9b7a5b754b797a4ba74b37497434271))).map Grid.toRows)
private def box13175_15_gram12_run0 : Option (Grid 12) := box13175_15_gram12_run0Rows.map Grid.ofRows
private theorem box13175_15_gram12_run0_eq : (box13175_15_gram11_left.bind (run row13175Orientation.signs 32 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74a974a37453745174a0549743914351435043927132402130421093b8a5b754b7b3a792a674b551b4b9a497a4ba74a974a3745374b18397439143814332402130421093b8a9b754b7b3a774b5a3b4b9a4ba74a37432402130a9b754b7b3a774b542a5b9a4a374a35484b39743324093b8a9b7a5b754b797a4ba74b37497434271)) = box13175_15_gram12_run0 := by decide +kernel

private def box13175_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram12_run0.bind (run row13175Orientation.signs 32 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74a974a37453745174a0549743914351435043927132402130421093b8a5b754b7b3a792a674b551b4b9a497a4ba74a974a3745374b18397439143814332402130))).map Grid.toRows)
private def box13175_15_gram12_run32 : Option (Grid 12) := box13175_15_gram12_run32Rows.map Grid.ofRows
private theorem box13175_15_gram12_run32_eq : (box13175_15_gram12_run0.bind (run row13175Orientation.signs 32 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74a974a37453745174a0549743914351435043927132402130421093b8a5b754b7b3a792a674b551b4b9a497a4ba74a974a3745374b18397439143814332402130)) = box13175_15_gram12_run32 := by decide +kernel

private def box13175_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram12_run32.bind (run row13175Orientation.signs 32 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74))).map Grid.toRows)
private def box13175_15_gram12_run64 : Option (Grid 12) := box13175_15_gram12_run64Rows.map Grid.ofRows
private theorem box13175_15_gram12_run64_eq : (box13175_15_gram12_run32.bind (run row13175Orientation.signs 32 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74)) = box13175_15_gram12_run64 := by decide +kernel

private def box13175_15_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram12_run64.bind (run row13175Orientation.signs 10 0xa296a254429342539243425132402130321093b8))).map Grid.toRows)
private def box13175_15_gram12_run96 : Option (Grid 12) := box13175_15_gram12_run96Rows.map Grid.ofRows
private theorem box13175_15_gram12_run96_eq : (box13175_15_gram12_run64.bind (run row13175Orientation.signs 10 0xa296a254429342539243425132402130321093b8)) = box13175_15_gram12_run96 := by decide +kernel

private theorem box13175_15_gram12_run : box13175_15_gram11_left.bind (run row13175Orientation.signs 106 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74a974a37453745174a0549743914351435043927132402130421093b8a5b754b7b3a792a674b551b4b9a497a4ba74a974a3745374b18397439143814332402130421093b8a9b754b7b3a774b5a3b4b9a4ba74a37432402130a9b754b7b3a774b542a5b9a4a374a35484b39743324093b8a9b7a5b754b797a4ba74b37497434271) = box13175_15_gram12_run96 :=
  run_from_eq row13175Orientation.signs 32 74 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74a974a37453745174a0549743914351435043927132402130421093b8a5b754b7b3a792a674b551b4b9a497a4ba74a974a3745374b18397439143814332402130421093b8a9b754b7b3a774b5a3b4b9a4ba74a37432402130a9b754b7b3a774b542a5b9a4a374a35484b39743324093b8a9b7a5b754b797a4ba74b37497434271 box13175_15_gram12_run0_eq (run_from_eq row13175Orientation.signs 32 42 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74a974a37453745174a0549743914351435043927132402130421093b8a5b754b7b3a792a674b551b4b9a497a4ba74a974a3745374b18397439143814332402130 box13175_15_gram12_run32_eq (run_from_eq row13175Orientation.signs 32 10 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74 box13175_15_gram12_run64_eq (box13175_15_gram12_run96_eq)))

def box13175_15_gram12 : Tree 12 := .close 106 0xa296a254429342539243425132402130321093b8a5b754b792a674b542a521a5a1b4b9a4ba74a9745374b174517442939743b14351439271425132a0213093b8a5b754b7b3a792a6a29674b5a3b4b9a497a4ba74a974a37453745174a0549743914351435043927132402130421093b8a5b754b7b3a792a674b551b4b9a497a4ba74a974a3745374b18397439143814332402130421093b8a9b754b7b3a774b5a3b4b9a4ba74a37432402130a9b754b7b3a774b542a5b9a4a374a35484b39743324093b8a9b7a5b754b797a4ba74b37497434271
private theorem box13175_15_gram12_checked : box13175_15_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box13175_15_gram12_run (by decide +kernel)

private def box13175_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram11_right.bind (run row13175Orientation.signs 11 0x93b8b3a742a5a37453745174a354a5b754b797a4ba74))).map Grid.toRows)
private def box13175_15_gram13_run0 : Option (Grid 12) := box13175_15_gram13_run0Rows.map Grid.ofRows
private theorem box13175_15_gram13_run0_eq : (box13175_15_gram11_right.bind (run row13175Orientation.signs 11 0x93b8b3a742a5a37453745174a354a5b754b797a4ba74)) = box13175_15_gram13_run0 := by decide +kernel

private theorem box13175_15_gram13_run : box13175_15_gram11_right.bind (run row13175Orientation.signs 11 0x93b8b3a742a5a37453745174a354a5b754b797a4ba74) = box13175_15_gram13_run0 :=
  box13175_15_gram13_run0_eq

private def box13175_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram13_run0 0 0 3 4 (59255115616709) false).map Grid.toRows)
private def box13175_15_gram13_left : Option (Grid 12) := box13175_15_gram13_leftRows.map Grid.ofRows
private theorem box13175_15_gram13_left_eq : splitChild? row13175Orientation.signs box13175_15_gram13_run0 0 0 3 4 (59255115616709) false = box13175_15_gram13_left := by decide +kernel

private def box13175_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram13_run0 0 0 3 4 (59255115616709) true).map Grid.toRows)
private def box13175_15_gram13_right : Option (Grid 12) := box13175_15_gram13_rightRows.map Grid.ofRows
private theorem box13175_15_gram13_right_eq : splitChild? row13175Orientation.signs box13175_15_gram13_run0 0 0 3 4 (59255115616709) true = box13175_15_gram13_right := by decide +kernel

private def box13175_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram13_left.bind (run row13175Orientation.signs 31 0xa296a974a25442939243a962a9713240972042a792a6a296974390439271a25142702170a94093b8a154a054b94397439143714351439043704350434031))).map Grid.toRows)
private def box13175_15_gram14_run0 : Option (Grid 12) := box13175_15_gram14_run0Rows.map Grid.ofRows
private theorem box13175_15_gram14_run0_eq : (box13175_15_gram13_left.bind (run row13175Orientation.signs 31 0xa296a974a25442939243a962a9713240972042a792a6a296974390439271a25142702170a94093b8a154a054b94397439143714351439043704350434031)) = box13175_15_gram14_run0 := by decide +kernel

private theorem box13175_15_gram14_run : box13175_15_gram13_left.bind (run row13175Orientation.signs 31 0xa296a974a25442939243a962a9713240972042a792a6a296974390439271a25142702170a94093b8a154a054b94397439143714351439043704350434031) = box13175_15_gram14_run0 :=
  box13175_15_gram14_run0_eq

def box13175_15_gram14 : Tree 12 := .close 31 0xa296a974a25442939243a962a9713240972042a792a6a296974390439271a25142702170a94093b8a154a054b94397439143714351439043704350434031
private theorem box13175_15_gram14_checked : box13175_15_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box13175_15_gram14_run (by decide +kernel)

private def box13175_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram13_right.bind (run row13175Orientation.signs 28 0x542042a542a7a2969243a940324042a7a29690435043927142702170a94093b8b3a7a3745374a054b9439743914371439043704350434031))).map Grid.toRows)
private def box13175_15_gram15_run0 : Option (Grid 12) := box13175_15_gram15_run0Rows.map Grid.ofRows
private theorem box13175_15_gram15_run0_eq : (box13175_15_gram13_right.bind (run row13175Orientation.signs 28 0x542042a542a7a2969243a940324042a7a29690435043927142702170a94093b8b3a7a3745374a054b9439743914371439043704350434031)) = box13175_15_gram15_run0 := by decide +kernel

private theorem box13175_15_gram15_run : box13175_15_gram13_right.bind (run row13175Orientation.signs 28 0x542042a542a7a2969243a940324042a7a29690435043927142702170a94093b8b3a7a3745374a054b9439743914371439043704350434031) = box13175_15_gram15_run0 :=
  box13175_15_gram15_run0_eq

def box13175_15_gram15 : Tree 12 := .close 28 0x542042a542a7a2969243a940324042a7a29690435043927142702170a94093b8b3a7a3745374a054b9439743914371439043704350434031
private theorem box13175_15_gram15_checked : box13175_15_gram15.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box13175_15_gram15_run (by decide +kernel)

def box13175_15_gram13 : Tree 12 := .split 11 0x93b8b3a742a5a37453745174a354a5b754b797a4ba74 3 4 (59255115616709) box13175_15_gram14 box13175_15_gram15
private theorem box13175_15_gram13_checked : box13175_15_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box13175_15_gram13_run box13175_15_gram13_left_eq box13175_15_gram13_right_eq box13175_15_gram14_checked box13175_15_gram15_checked

def box13175_15_gram11 : Tree 12 := .split 16 0xa94051404210a0549043213093b832709340534090b8b0437043504390414031 4 7 (-102590320957361) box13175_15_gram12 box13175_15_gram13
private theorem box13175_15_gram11_checked : box13175_15_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box13175_15_gram11_run box13175_15_gram11_left_eq box13175_15_gram11_right_eq box13175_15_gram12_checked box13175_15_gram13_checked

def box13175_15_gram5 : Tree 12 := .split 3 0xb054705454b7 3 4 (49462201062340) box13175_15_gram6 box13175_15_gram11
private theorem box13175_15_gram5_checked : box13175_15_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_15_gram5_run box13175_15_gram5_left_eq box13175_15_gram5_right_eq box13175_15_gram6_checked box13175_15_gram11_checked

private def box13175_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram4_right.bind (run row13175Orientation.signs 26 0x213095b853b874a5b875a1549083875393b853b8a5b7b3a7b875ba7453745174a35470545173875351a774a55374a5b754a7ba74))).map Grid.toRows)
private def box13175_15_gram16_run0 : Option (Grid 12) := box13175_15_gram16_run0Rows.map Grid.ofRows
private theorem box13175_15_gram16_run0_eq : (box13175_15_gram4_right.bind (run row13175Orientation.signs 26 0x213095b853b874a5b875a1549083875393b853b8a5b7b3a7b875ba7453745174a35470545173875351a774a55374a5b754a7ba74)) = box13175_15_gram16_run0 := by decide +kernel

private theorem box13175_15_gram16_run : box13175_15_gram4_right.bind (run row13175Orientation.signs 26 0x213095b853b874a5b875a1549083875393b853b8a5b7b3a7b875ba7453745174a35470545173875351a774a55374a5b754a7ba74) = box13175_15_gram16_run0 :=
  box13175_15_gram16_run0_eq

private def box13175_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram16_run0 0 0 3 4 (49462201062340) false).map Grid.toRows)
private def box13175_15_gram16_left : Option (Grid 12) := box13175_15_gram16_leftRows.map Grid.ofRows
private theorem box13175_15_gram16_left_eq : splitChild? row13175Orientation.signs box13175_15_gram16_run0 0 0 3 4 (49462201062340) false = box13175_15_gram16_left := by decide +kernel

private def box13175_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram16_run0 0 0 3 4 (49462201062340) true).map Grid.toRows)
private def box13175_15_gram16_right : Option (Grid 12) := box13175_15_gram16_rightRows.map Grid.ofRows
private theorem box13175_15_gram16_right_eq : splitChild? row13175Orientation.signs box13175_15_gram16_run0 0 0 3 4 (49462201062340) true = box13175_15_gram16_right := by decide +kernel

private def box13175_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram16_left.bind (run row13175Orientation.signs 32 0x321032b993b8219792a6a9859785b385b875a875a97453749174b25495b374b354b37183a8738753b9439743954391438143a2514251217093b89785b3855374a1548473b9439543514370434031))).map Grid.toRows)
private def box13175_15_gram17_run0 : Option (Grid 12) := box13175_15_gram17_run0Rows.map Grid.ofRows
private theorem box13175_15_gram17_run0_eq : (box13175_15_gram16_left.bind (run row13175Orientation.signs 32 0x321032b993b8219792a6a9859785b385b875a875a97453749174b25495b374b354b37183a8738753b9439743954391438143a2514251217093b89785b3855374a1548473b9439543514370434031)) = box13175_15_gram17_run0 := by decide +kernel

private def box13175_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram17_run0.bind (run row13175Orientation.signs 7 0x321032b993b8219792a6a9859785))).map Grid.toRows)
private def box13175_15_gram17_run32 : Option (Grid 12) := box13175_15_gram17_run32Rows.map Grid.ofRows
private theorem box13175_15_gram17_run32_eq : (box13175_15_gram17_run0.bind (run row13175Orientation.signs 7 0x321032b993b8219792a6a9859785)) = box13175_15_gram17_run32 := by decide +kernel

private theorem box13175_15_gram17_run : box13175_15_gram16_left.bind (run row13175Orientation.signs 39 0x321032b993b8219792a6a9859785b385b875a875a97453749174b25495b374b354b37183a8738753b9439743954391438143a2514251217093b89785b3855374a1548473b9439543514370434031) = box13175_15_gram17_run32 :=
  run_from_eq row13175Orientation.signs 32 7 0x321032b993b8219792a6a9859785b385b875a875a97453749174b25495b374b354b37183a8738753b9439743954391438143a2514251217093b89785b3855374a1548473b9439543514370434031 box13175_15_gram17_run0_eq (box13175_15_gram17_run32_eq)

def box13175_15_gram17 : Tree 12 := .close 39 0x321032b993b8219792a6a9859785b385b875a875a97453749174b25495b374b354b37183a8738753b9439743954391438143a2514251217093b89785b3855374a1548473b9439543514370434031
private theorem box13175_15_gram17_checked : box13175_15_gram17.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box13175_15_gram17_run (by decide +kernel)

private def box13175_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram16_right.bind (run row13175Orientation.signs 27 0x9043905295b893b892a6a985b875a875a8738753b943954350439271a251217093b8b3a797855374a354954391437143514370434031))).map Grid.toRows)
private def box13175_15_gram18_run0 : Option (Grid 12) := box13175_15_gram18_run0Rows.map Grid.ofRows
private theorem box13175_15_gram18_run0_eq : (box13175_15_gram16_right.bind (run row13175Orientation.signs 27 0x9043905295b893b892a6a985b875a875a8738753b943954350439271a251217093b8b3a797855374a354954391437143514370434031)) = box13175_15_gram18_run0 := by decide +kernel

private theorem box13175_15_gram18_run : box13175_15_gram16_right.bind (run row13175Orientation.signs 27 0x9043905295b893b892a6a985b875a875a8738753b943954350439271a251217093b8b3a797855374a354954391437143514370434031) = box13175_15_gram18_run0 :=
  box13175_15_gram18_run0_eq

def box13175_15_gram18 : Tree 12 := .close 27 0x9043905295b893b892a6a985b875a875a8738753b943954350439271a251217093b8b3a797855374a354954391437143514370434031
private theorem box13175_15_gram18_checked : box13175_15_gram18.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box13175_15_gram18_run (by decide +kernel)

def box13175_15_gram16 : Tree 12 := .split 26 0x213095b853b874a5b875a1549083875393b853b8a5b7b3a7b875ba7453745174a35470545173875351a774a55374a5b754a7ba74 3 4 (49462201062340) box13175_15_gram17 box13175_15_gram18
private theorem box13175_15_gram16_checked : box13175_15_gram16.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_15_gram16_run box13175_15_gram16_left_eq box13175_15_gram16_right_eq box13175_15_gram17_checked box13175_15_gram18_checked

def box13175_15_gram4 : Tree 12 := .split 0 0x0 4 7 (-84154388221791) box13175_15_gram5 box13175_15_gram16
theorem box13175_15_gram4_checked : box13175_15_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_15_gram4_run box13175_15_gram4_left_eq box13175_15_gram4_right_eq box13175_15_gram5_checked box13175_15_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
