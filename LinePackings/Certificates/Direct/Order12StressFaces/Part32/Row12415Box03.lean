module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12415_3_start : Option (Grid 12) := box12415_3_startRows.map Grid.ofRows
private theorem box12415_3_start_eq : (some (angleStart row12415Pattern row12415Cuts (204896190859312, 205265626766245))) = box12415_3_start := by decide +kernel

private def box12415_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_start.bind (run row12415Orientation.signs 24 0x40314310b4a9408686b4ba94ba643270b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba94ba644031b4a961a4ba646372))).map Grid.toRows)
private def box12415_3_gram0_run0 : Option (Grid 12) := box12415_3_gram0_run0Rows.map Grid.ofRows
private theorem box12415_3_gram0_run0_eq : (box12415_3_start.bind (run row12415Orientation.signs 24 0x40314310b4a9408686b4ba94ba643270b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba94ba644031b4a961a4ba646372)) = box12415_3_gram0_run0 := by decide +kernel

private theorem box12415_3_gram0_run : box12415_3_start.bind (run row12415Orientation.signs 24 0x40314310b4a9408686b4ba94ba643270b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba94ba644031b4a961a4ba646372) = box12415_3_gram0_run0 :=
  box12415_3_gram0_run0_eq

private def box12415_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram0_run0 0 0 1 5 (115273992475559) false).map Grid.toRows)
private def box12415_3_gram0_left : Option (Grid 12) := box12415_3_gram0_leftRows.map Grid.ofRows
private theorem box12415_3_gram0_left_eq : splitChild? row12415Orientation.signs box12415_3_gram0_run0 0 0 1 5 (115273992475559) false = box12415_3_gram0_left := by decide +kernel

private def box12415_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram0_run0 0 0 1 5 (115273992475559) true).map Grid.toRows)
private def box12415_3_gram0_right : Option (Grid 12) := box12415_3_gram0_rightRows.map Grid.ofRows
private theorem box12415_3_gram0_right_eq : splitChild? row12415Orientation.signs box12415_3_gram0_run0 0 0 1 5 (115273992475559) true = box12415_3_gram0_right := by decide +kernel

private def box12415_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram0_left.bind (run row12415Orientation.signs 32 0x403132704310b4a9408698b486b4ba94ba64708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba64b4a9ba94ba64))).map Grid.toRows)
private def box12415_3_gram1_run0 : Option (Grid 12) := box12415_3_gram1_run0Rows.map Grid.ofRows
private theorem box12415_3_gram1_run0_eq : (box12415_3_gram0_left.bind (run row12415Orientation.signs 32 0x403132704310b4a9408698b486b4ba94ba64708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba64b4a9ba94ba64)) = box12415_3_gram1_run0 := by decide +kernel

private def box12415_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram1_run0.bind (run row12415Orientation.signs 10 0x403132704310b4a9408698b486b4ba94ba647081))).map Grid.toRows)
private def box12415_3_gram1_run32 : Option (Grid 12) := box12415_3_gram1_run32Rows.map Grid.ofRows
private theorem box12415_3_gram1_run32_eq : (box12415_3_gram1_run0.bind (run row12415Orientation.signs 10 0x403132704310b4a9408698b486b4ba94ba647081)) = box12415_3_gram1_run32 := by decide +kernel

private theorem box12415_3_gram1_run : box12415_3_gram0_left.bind (run row12415Orientation.signs 42 0x403132704310b4a9408698b486b4ba94ba64708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba64b4a9ba94ba64) = box12415_3_gram1_run32 :=
  run_from_eq row12415Orientation.signs 32 10 0x403132704310b4a9408698b486b4ba94ba64708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba64b4a9ba94ba64 box12415_3_gram1_run0_eq (box12415_3_gram1_run32_eq)

private def box12415_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram1_run32 0 0 3 5 (-103897405629161) false).map Grid.toRows)
private def box12415_3_gram1_left : Option (Grid 12) := box12415_3_gram1_leftRows.map Grid.ofRows
private theorem box12415_3_gram1_left_eq : splitChild? row12415Orientation.signs box12415_3_gram1_run32 0 0 3 5 (-103897405629161) false = box12415_3_gram1_left := by decide +kernel

private def box12415_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram1_run32 0 0 3 5 (-103897405629161) true).map Grid.toRows)
private def box12415_3_gram1_right : Option (Grid 12) := box12415_3_gram1_rightRows.map Grid.ofRows
private theorem box12415_3_gram1_right_eq : splitChild? row12415Orientation.signs box12415_3_gram1_run32 0 0 3 5 (-103897405629161) true = box12415_3_gram1_right := by decide +kernel

private def box12415_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram1_left.bind (run row12415Orientation.signs 5 0x32412130324142532130))).map Grid.toRows)
private def box12415_3_gram2_run0 : Option (Grid 12) := box12415_3_gram2_run0Rows.map Grid.ofRows
private theorem box12415_3_gram2_run0_eq : (box12415_3_gram1_left.bind (run row12415Orientation.signs 5 0x32412130324142532130)) = box12415_3_gram2_run0 := by decide +kernel

private theorem box12415_3_gram2_run : box12415_3_gram1_left.bind (run row12415Orientation.signs 5 0x32412130324142532130) = box12415_3_gram2_run0 :=
  box12415_3_gram2_run0_eq

private def box12415_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram2_run0 0 0 1 5 (70278175330216) false).map Grid.toRows)
private def box12415_3_gram2_left : Option (Grid 12) := box12415_3_gram2_leftRows.map Grid.ofRows
private theorem box12415_3_gram2_left_eq : splitChild? row12415Orientation.signs box12415_3_gram2_run0 0 0 1 5 (70278175330216) false = box12415_3_gram2_left := by decide +kernel

private def box12415_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram2_run0 0 0 1 5 (70278175330216) true).map Grid.toRows)
private def box12415_3_gram2_right : Option (Grid 12) := box12415_3_gram2_rightRows.map Grid.ofRows
private theorem box12415_3_gram2_right_eq : splitChild? row12415Orientation.signs box12415_3_gram2_run0 0 0 1 5 (70278175330216) true = box12415_3_gram2_right := by decide +kernel

private def box12415_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram2_left.bind (run row12415Orientation.signs 2 0xa154a571))).map Grid.toRows)
private def box12415_3_gram3_run0 : Option (Grid 12) := box12415_3_gram3_run0Rows.map Grid.ofRows
private theorem box12415_3_gram3_run0_eq : (box12415_3_gram2_left.bind (run row12415Orientation.signs 2 0xa154a571)) = box12415_3_gram3_run0 := by decide +kernel

private theorem box12415_3_gram3_run : box12415_3_gram2_left.bind (run row12415Orientation.signs 2 0xa154a571) = box12415_3_gram3_run0 :=
  box12415_3_gram3_run0_eq

def box12415_3_gram3 : Tree 12 := .close 2 0xa154a571
private theorem box12415_3_gram3_checked : box12415_3_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12415_3_gram3_run (by decide +kernel)

private def box12415_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram2_right.bind (run row12415Orientation.signs 14 0x87638753637276a17621632153212130612032106384608421532130))).map Grid.toRows)
private def box12415_3_gram4_run0 : Option (Grid 12) := box12415_3_gram4_run0Rows.map Grid.ofRows
private theorem box12415_3_gram4_run0_eq : (box12415_3_gram2_right.bind (run row12415Orientation.signs 14 0x87638753637276a17621632153212130612032106384608421532130)) = box12415_3_gram4_run0 := by decide +kernel

private theorem box12415_3_gram4_run : box12415_3_gram2_right.bind (run row12415Orientation.signs 14 0x87638753637276a17621632153212130612032106384608421532130) = box12415_3_gram4_run0 :=
  box12415_3_gram4_run0_eq

def box12415_3_gram4 : Tree 12 := .close 14 0x87638753637276a17621632153212130612032106384608421532130
private theorem box12415_3_gram4_checked : box12415_3_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12415_3_gram4_run (by decide +kernel)

def box12415_3_gram2 : Tree 12 := .split 5 0x32412130324142532130 1 5 (70278175330216) box12415_3_gram3 box12415_3_gram4
private theorem box12415_3_gram2_checked : box12415_3_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12415_3_gram2_run box12415_3_gram2_left_eq box12415_3_gram2_right_eq box12415_3_gram3_checked box12415_3_gram4_checked

private def box12415_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram1_right.bind (run row12415Orientation.signs 10 0xb384a06243106084403143106584403121304310))).map Grid.toRows)
private def box12415_3_gram5_run0 : Option (Grid 12) := box12415_3_gram5_run0Rows.map Grid.ofRows
private theorem box12415_3_gram5_run0_eq : (box12415_3_gram1_right.bind (run row12415Orientation.signs 10 0xb384a06243106084403143106584403121304310)) = box12415_3_gram5_run0 := by decide +kernel

private theorem box12415_3_gram5_run : box12415_3_gram1_right.bind (run row12415Orientation.signs 10 0xb384a06243106084403143106584403121304310) = box12415_3_gram5_run0 :=
  box12415_3_gram5_run0_eq

private def box12415_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram5_run0 0 0 1 5 (70278175330216) false).map Grid.toRows)
private def box12415_3_gram5_left : Option (Grid 12) := box12415_3_gram5_leftRows.map Grid.ofRows
private theorem box12415_3_gram5_left_eq : splitChild? row12415Orientation.signs box12415_3_gram5_run0 0 0 1 5 (70278175330216) false = box12415_3_gram5_left := by decide +kernel

private def box12415_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram5_run0 0 0 1 5 (70278175330216) true).map Grid.toRows)
private def box12415_3_gram5_right : Option (Grid 12) := box12415_3_gram5_rightRows.map Grid.ofRows
private theorem box12415_3_gram5_right_eq : splitChild? row12415Orientation.signs box12415_3_gram5_run0 0 0 1 5 (70278175330216) true = box12415_3_gram5_right := by decide +kernel

private def box12415_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram5_left.bind (run row12415Orientation.signs 2 0xa154a571))).map Grid.toRows)
private def box12415_3_gram6_run0 : Option (Grid 12) := box12415_3_gram6_run0Rows.map Grid.ofRows
private theorem box12415_3_gram6_run0_eq : (box12415_3_gram5_left.bind (run row12415Orientation.signs 2 0xa154a571)) = box12415_3_gram6_run0 := by decide +kernel

private theorem box12415_3_gram6_run : box12415_3_gram5_left.bind (run row12415Orientation.signs 2 0xa154a571) = box12415_3_gram6_run0 :=
  box12415_3_gram6_run0_eq

def box12415_3_gram6 : Tree 12 := .close 2 0xa154a571
private theorem box12415_3_gram6_checked : box12415_3_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box12415_3_gram6_run (by decide +kernel)

private theorem box12415_3_gram7_run : box12415_3_gram5_right.bind (run row12415Orientation.signs 0 0x0) = box12415_3_gram5_right :=
  run_from_zero row12415Orientation.signs 0 box12415_3_gram5_right

private def box12415_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram5_right 0 0 3 5 (-60362835392902) false).map Grid.toRows)
private def box12415_3_gram7_left : Option (Grid 12) := box12415_3_gram7_leftRows.map Grid.ofRows
private theorem box12415_3_gram7_left_eq : splitChild? row12415Orientation.signs box12415_3_gram5_right 0 0 3 5 (-60362835392902) false = box12415_3_gram7_left := by decide +kernel

private def box12415_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram5_right 0 0 3 5 (-60362835392902) true).map Grid.toRows)
private def box12415_3_gram7_right : Option (Grid 12) := box12415_3_gram7_rightRows.map Grid.ofRows
private theorem box12415_3_gram7_right_eq : splitChild? row12415Orientation.signs box12415_3_gram5_right 0 0 3 5 (-60362835392902) true = box12415_3_gram7_right := by decide +kernel

private def box12415_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram7_left.bind (run row12415Orientation.signs 3 0x827187534253))).map Grid.toRows)
private def box12415_3_gram8_run0 : Option (Grid 12) := box12415_3_gram8_run0Rows.map Grid.ofRows
private theorem box12415_3_gram8_run0_eq : (box12415_3_gram7_left.bind (run row12415Orientation.signs 3 0x827187534253)) = box12415_3_gram8_run0 := by decide +kernel

private theorem box12415_3_gram8_run : box12415_3_gram7_left.bind (run row12415Orientation.signs 3 0x827187534253) = box12415_3_gram8_run0 :=
  box12415_3_gram8_run0_eq

private def box12415_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram8_run0 0 0 1 5 (92776083902887) false).map Grid.toRows)
private def box12415_3_gram8_left : Option (Grid 12) := box12415_3_gram8_leftRows.map Grid.ofRows
private theorem box12415_3_gram8_left_eq : splitChild? row12415Orientation.signs box12415_3_gram8_run0 0 0 1 5 (92776083902887) false = box12415_3_gram8_left := by decide +kernel

private def box12415_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_3_gram8_run0 0 0 1 5 (92776083902887) true).map Grid.toRows)
private def box12415_3_gram8_right : Option (Grid 12) := box12415_3_gram8_rightRows.map Grid.ofRows
private theorem box12415_3_gram8_right_eq : splitChild? row12415Orientation.signs box12415_3_gram8_run0 0 0 1 5 (92776083902887) true = box12415_3_gram8_right := by decide +kernel

private def box12415_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram8_left.bind (run row12415Orientation.signs 32 0x6430631064a861a860a8a0864086a8b486b463b4ba94b384a084814380436152403121a021304310a8b984b9b4a9a2b6b286a0864086a8759875a8b498b486b495a4ba846084a081a051a5413240a8b984b9a8759875817595a4a154a5714251a5415031))).map Grid.toRows)
private def box12415_3_gram9_run0 : Option (Grid 12) := box12415_3_gram9_run0Rows.map Grid.ofRows
private theorem box12415_3_gram9_run0_eq : (box12415_3_gram8_left.bind (run row12415Orientation.signs 32 0x6430631064a861a860a8a0864086a8b486b463b4ba94b384a084814380436152403121a021304310a8b984b9b4a9a2b6b286a0864086a8759875a8b498b486b495a4ba846084a081a051a5413240a8b984b9a8759875817595a4a154a5714251a5415031)) = box12415_3_gram9_run0 := by decide +kernel

private def box12415_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram9_run0.bind (run row12415Orientation.signs 18 0x6430631064a861a860a8a0864086a8b486b463b4ba94b384a084814380436152403121a0))).map Grid.toRows)
private def box12415_3_gram9_run32 : Option (Grid 12) := box12415_3_gram9_run32Rows.map Grid.ofRows
private theorem box12415_3_gram9_run32_eq : (box12415_3_gram9_run0.bind (run row12415Orientation.signs 18 0x6430631064a861a860a8a0864086a8b486b463b4ba94b384a084814380436152403121a0)) = box12415_3_gram9_run32 := by decide +kernel

private theorem box12415_3_gram9_run : box12415_3_gram8_left.bind (run row12415Orientation.signs 50 0x6430631064a861a860a8a0864086a8b486b463b4ba94b384a084814380436152403121a021304310a8b984b9b4a9a2b6b286a0864086a8759875a8b498b486b495a4ba846084a081a051a5413240a8b984b9a8759875817595a4a154a5714251a5415031) = box12415_3_gram9_run32 :=
  run_from_eq row12415Orientation.signs 32 18 0x6430631064a861a860a8a0864086a8b486b463b4ba94b384a084814380436152403121a021304310a8b984b9b4a9a2b6b286a0864086a8759875a8b498b486b495a4ba846084a081a051a5413240a8b984b9a8759875817595a4a154a5714251a5415031 box12415_3_gram9_run0_eq (box12415_3_gram9_run32_eq)

def box12415_3_gram9 : Tree 12 := .close 50 0x6430631064a861a860a8a0864086a8b486b463b4ba94b384a084814380436152403121a021304310a8b984b9b4a9a2b6b286a0864086a8759875a8b498b486b495a4ba846084a081a051a5413240a8b984b9a8759875817595a4a154a5714251a5415031
private theorem box12415_3_gram9_checked : box12415_3_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_3_gram9_run (by decide +kernel)

private def box12415_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram8_right.bind (run row12415Orientation.signs 32 0x321032a62164615421544263a37263726172634276a1a271a26142516521432121306120321042b62154b243425143212130321042b6a276b3846384b2434251213043103210215340515031))).map Grid.toRows)
private def box12415_3_gram10_run0 : Option (Grid 12) := box12415_3_gram10_run0Rows.map Grid.ofRows
private theorem box12415_3_gram10_run0_eq : (box12415_3_gram8_right.bind (run row12415Orientation.signs 32 0x321032a62164615421544263a37263726172634276a1a271a26142516521432121306120321042b62154b243425143212130321042b6a276b3846384b2434251213043103210215340515031)) = box12415_3_gram10_run0 := by decide +kernel

private def box12415_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram10_run0.bind (run row12415Orientation.signs 6 0x321032a62164615421544263))).map Grid.toRows)
private def box12415_3_gram10_run32 : Option (Grid 12) := box12415_3_gram10_run32Rows.map Grid.ofRows
private theorem box12415_3_gram10_run32_eq : (box12415_3_gram10_run0.bind (run row12415Orientation.signs 6 0x321032a62164615421544263)) = box12415_3_gram10_run32 := by decide +kernel

private theorem box12415_3_gram10_run : box12415_3_gram8_right.bind (run row12415Orientation.signs 38 0x321032a62164615421544263a37263726172634276a1a271a26142516521432121306120321042b62154b243425143212130321042b6a276b3846384b2434251213043103210215340515031) = box12415_3_gram10_run32 :=
  run_from_eq row12415Orientation.signs 32 6 0x321032a62164615421544263a37263726172634276a1a271a26142516521432121306120321042b62154b243425143212130321042b6a276b3846384b2434251213043103210215340515031 box12415_3_gram10_run0_eq (box12415_3_gram10_run32_eq)

def box12415_3_gram10 : Tree 12 := .close 38 0x321032a62164615421544263a37263726172634276a1a271a26142516521432121306120321042b62154b243425143212130321042b6a276b3846384b2434251213043103210215340515031
private theorem box12415_3_gram10_checked : box12415_3_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box12415_3_gram10_run (by decide +kernel)

def box12415_3_gram8 : Tree 12 := .split 3 0x827187534253 1 5 (92776083902887) box12415_3_gram9 box12415_3_gram10
private theorem box12415_3_gram8_checked : box12415_3_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box12415_3_gram8_run box12415_3_gram8_left_eq box12415_3_gram8_right_eq box12415_3_gram9_checked box12415_3_gram10_checked

private def box12415_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram7_right.bind (run row12415Orientation.signs 3 0x875353878753))).map Grid.toRows)
private def box12415_3_gram11_run0 : Option (Grid 12) := box12415_3_gram11_run0Rows.map Grid.ofRows
private theorem box12415_3_gram11_run0_eq : (box12415_3_gram7_right.bind (run row12415Orientation.signs 3 0x875353878753)) = box12415_3_gram11_run0 := by decide +kernel

private theorem box12415_3_gram11_run : box12415_3_gram7_right.bind (run row12415Orientation.signs 3 0x875353878753) = box12415_3_gram11_run0 :=
  box12415_3_gram11_run0_eq

def box12415_3_gram11 : Tree 12 := .close 3 0x875353878753
private theorem box12415_3_gram11_checked : box12415_3_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box12415_3_gram11_run (by decide +kernel)

def box12415_3_gram7 : Tree 12 := .split 0 0x0 3 5 (-60362835392902) box12415_3_gram8 box12415_3_gram11
private theorem box12415_3_gram7_checked : box12415_3_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box12415_3_gram7_run box12415_3_gram7_left_eq box12415_3_gram7_right_eq box12415_3_gram8_checked box12415_3_gram11_checked

def box12415_3_gram5 : Tree 12 := .split 10 0xb384a06243106084403143106584403121304310 1 5 (70278175330216) box12415_3_gram6 box12415_3_gram7
private theorem box12415_3_gram5_checked : box12415_3_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12415_3_gram5_run box12415_3_gram5_left_eq box12415_3_gram5_right_eq box12415_3_gram6_checked box12415_3_gram7_checked

def box12415_3_gram1 : Tree 12 := .split 42 0x403132704310b4a9408698b486b4ba94ba64708140314310b4a9408686b4ba94ba64814340314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba6440314310b4a9408686b4ba94ba64b4a9ba94ba64 3 5 (-103897405629161) box12415_3_gram2 box12415_3_gram5
private theorem box12415_3_gram1_checked : box12415_3_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12415_3_gram1_run box12415_3_gram1_left_eq box12415_3_gram1_right_eq box12415_3_gram2_checked box12415_3_gram5_checked

private def box12415_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram0_right.bind (run row12415Orientation.signs 32 0x215442636372517276a1632143212130612032106384608421546372517242a1a2717621213061204310321042b6b286408686b4827121303210b4a92175ba94ba648143875121304310))).map Grid.toRows)
private def box12415_3_gram12_run0 : Option (Grid 12) := box12415_3_gram12_run0Rows.map Grid.ofRows
private theorem box12415_3_gram12_run0_eq : (box12415_3_gram0_right.bind (run row12415Orientation.signs 32 0x215442636372517276a1632143212130612032106384608421546372517242a1a2717621213061204310321042b6b286408686b4827121303210b4a92175ba94ba648143875121304310)) = box12415_3_gram12_run0 := by decide +kernel

private def box12415_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_3_gram12_run0.bind (run row12415Orientation.signs 5 0x215442636372517276a1))).map Grid.toRows)
private def box12415_3_gram12_run32 : Option (Grid 12) := box12415_3_gram12_run32Rows.map Grid.ofRows
private theorem box12415_3_gram12_run32_eq : (box12415_3_gram12_run0.bind (run row12415Orientation.signs 5 0x215442636372517276a1)) = box12415_3_gram12_run32 := by decide +kernel

private theorem box12415_3_gram12_run : box12415_3_gram0_right.bind (run row12415Orientation.signs 37 0x215442636372517276a1632143212130612032106384608421546372517242a1a2717621213061204310321042b6b286408686b4827121303210b4a92175ba94ba648143875121304310) = box12415_3_gram12_run32 :=
  run_from_eq row12415Orientation.signs 32 5 0x215442636372517276a1632143212130612032106384608421546372517242a1a2717621213061204310321042b6b286408686b4827121303210b4a92175ba94ba648143875121304310 box12415_3_gram12_run0_eq (box12415_3_gram12_run32_eq)

def box12415_3_gram12 : Tree 12 := .close 37 0x215442636372517276a1632143212130612032106384608421546372517242a1a2717621213061204310321042b6b286408686b4827121303210b4a92175ba94ba648143875121304310
private theorem box12415_3_gram12_checked : box12415_3_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box12415_3_gram12_run (by decide +kernel)

def box12415_3_gram0 : Tree 12 := .split 24 0x40314310b4a9408686b4ba94ba643270b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba94ba644031b4a961a4ba646372 1 5 (115273992475559) box12415_3_gram1 box12415_3_gram12
private theorem box12415_3_gram0_checked : box12415_3_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_3_start = true :=
  Tree.checkToFrom_split_eq box12415_3_gram0_run box12415_3_gram0_left_eq box12415_3_gram0_right_eq box12415_3_gram1_checked box12415_3_gram12_checked

def box12415_3 : CoherenceTree 12 := .box box12415_3_gram0

theorem box12415_3_checked : box12415_3.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12415_3_gram0)
    box12415_3_start_eq box12415_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
