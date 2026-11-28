module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12415_8_start : Option (Grid 12) := box12415_8_startRows.map Grid.ofRows
private theorem box12415_8_start_eq : (some (angleStart row12415Pattern row12415Cuts (206743370393976, 207112806300908))) = box12415_8_start := by decide +kernel

private def box12415_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_start.bind (run row12415Orientation.signs 27 0x96baba94b4a9ba94ba642130b4a9ba94ba643270b4a9ba94b4a9ba94ba64b4a9a276ba94ba6481434381b4a9ba648143b4a992a761a4))).map Grid.toRows)
private def box12415_8_gram0_run0 : Option (Grid 12) := box12415_8_gram0_run0Rows.map Grid.ofRows
private theorem box12415_8_gram0_run0_eq : (box12415_8_start.bind (run row12415Orientation.signs 27 0x96baba94b4a9ba94ba642130b4a9ba94ba643270b4a9ba94b4a9ba94ba64b4a9a276ba94ba6481434381b4a9ba648143b4a992a761a4)) = box12415_8_gram0_run0 := by decide +kernel

private theorem box12415_8_gram0_run : box12415_8_start.bind (run row12415Orientation.signs 27 0x96baba94b4a9ba94ba642130b4a9ba94ba643270b4a9ba94b4a9ba94ba64b4a9a276ba94ba6481434381b4a9ba648143b4a992a761a4) = box12415_8_gram0_run0 :=
  box12415_8_gram0_run0_eq

private def box12415_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram0_run0 0 0 3 5 (-114671920349500) false).map Grid.toRows)
private def box12415_8_gram0_left : Option (Grid 12) := box12415_8_gram0_leftRows.map Grid.ofRows
private theorem box12415_8_gram0_left_eq : splitChild? row12415Orientation.signs box12415_8_gram0_run0 0 0 3 5 (-114671920349500) false = box12415_8_gram0_left := by decide +kernel

private def box12415_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram0_run0 0 0 3 5 (-114671920349500) true).map Grid.toRows)
private def box12415_8_gram0_right : Option (Grid 12) := box12415_8_gram0_rightRows.map Grid.ofRows
private theorem box12415_8_gram0_right_eq : splitChild? row12415Orientation.signs box12415_8_gram0_run0 0 0 3 5 (-114671920349500) true = box12415_8_gram0_right := by decide +kernel

private def box12415_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram0_left.bind (run row12415Orientation.signs 16 0x84b9987595a4a573875353a7a543a372a32121303210a2412130321021a44253))).map Grid.toRows)
private def box12415_8_gram1_run0 : Option (Grid 12) := box12415_8_gram1_run0Rows.map Grid.ofRows
private theorem box12415_8_gram1_run0_eq : (box12415_8_gram0_left.bind (run row12415Orientation.signs 16 0x84b9987595a4a573875353a7a543a372a32121303210a2412130321021a44253)) = box12415_8_gram1_run0 := by decide +kernel

private theorem box12415_8_gram1_run : box12415_8_gram0_left.bind (run row12415Orientation.signs 16 0x84b9987595a4a573875353a7a543a372a32121303210a2412130321021a44253) = box12415_8_gram1_run0 :=
  box12415_8_gram1_run0_eq

def box12415_8_gram1 : Tree 12 := .close 16 0x84b9987595a4a573875353a7a543a372a32121303210a2412130321021a44253
private theorem box12415_8_gram1_checked : box12415_8_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box12415_8_gram1_run (by decide +kernel)

private def box12415_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram0_right.bind (run row12415Orientation.signs 28 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba949384ba6486b9b4a9987598b4ba648753))).map Grid.toRows)
private def box12415_8_gram2_run0 : Option (Grid 12) := box12415_8_gram2_run0Rows.map Grid.ofRows
private theorem box12415_8_gram2_run0_eq : (box12415_8_gram0_right.bind (run row12415Orientation.signs 28 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba949384ba6486b9b4a9987598b4ba648753)) = box12415_8_gram2_run0 := by decide +kernel

private theorem box12415_8_gram2_run : box12415_8_gram0_right.bind (run row12415Orientation.signs 28 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba949384ba6486b9b4a9987598b4ba648753) = box12415_8_gram2_run0 :=
  box12415_8_gram2_run0_eq

private def box12415_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram2_run0 0 0 1 5 (115467011413866) false).map Grid.toRows)
private def box12415_8_gram2_left : Option (Grid 12) := box12415_8_gram2_leftRows.map Grid.ofRows
private theorem box12415_8_gram2_left_eq : splitChild? row12415Orientation.signs box12415_8_gram2_run0 0 0 1 5 (115467011413866) false = box12415_8_gram2_left := by decide +kernel

private def box12415_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram2_run0 0 0 1 5 (115467011413866) true).map Grid.toRows)
private def box12415_8_gram2_right : Option (Grid 12) := box12415_8_gram2_rightRows.map Grid.ofRows
private theorem box12415_8_gram2_right_eq : splitChild? row12415Orientation.signs box12415_8_gram2_run0 0 0 1 5 (115467011413866) true = box12415_8_gram2_right := by decide +kernel

private def box12415_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram2_left.bind (run row12415Orientation.signs 5 0xb4a998b486b4ba94ba64))).map Grid.toRows)
private def box12415_8_gram3_run0 : Option (Grid 12) := box12415_8_gram3_run0Rows.map Grid.ofRows
private theorem box12415_8_gram3_run0_eq : (box12415_8_gram2_left.bind (run row12415Orientation.signs 5 0xb4a998b486b4ba94ba64)) = box12415_8_gram3_run0 := by decide +kernel

private theorem box12415_8_gram3_run : box12415_8_gram2_left.bind (run row12415Orientation.signs 5 0xb4a998b486b4ba94ba64) = box12415_8_gram3_run0 :=
  box12415_8_gram3_run0_eq

private def box12415_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram3_run0 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box12415_8_gram3_left : Option (Grid 12) := box12415_8_gram3_leftRows.map Grid.ofRows
private theorem box12415_8_gram3_left_eq : splitChild? row12415Orientation.signs box12415_8_gram3_run0 0 0 3 5 (-68451477373796) false = box12415_8_gram3_left := by decide +kernel

private def box12415_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram3_run0 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box12415_8_gram3_right : Option (Grid 12) := box12415_8_gram3_rightRows.map Grid.ofRows
private theorem box12415_8_gram3_right_eq : splitChild? row12415Orientation.signs box12415_8_gram3_run0 0 0 3 5 (-68451477373796) true = box12415_8_gram3_right := by decide +kernel

private def box12415_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram3_left.bind (run row12415Orientation.signs 1 0x4253))).map Grid.toRows)
private def box12415_8_gram4_run0 : Option (Grid 12) := box12415_8_gram4_run0Rows.map Grid.ofRows
private theorem box12415_8_gram4_run0_eq : (box12415_8_gram3_left.bind (run row12415Orientation.signs 1 0x4253)) = box12415_8_gram4_run0 := by decide +kernel

private theorem box12415_8_gram4_run : box12415_8_gram3_left.bind (run row12415Orientation.signs 1 0x4253) = box12415_8_gram4_run0 :=
  box12415_8_gram4_run0_eq

private def box12415_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram4_run0 0 0 1 5 (71010625505894) false).map Grid.toRows)
private def box12415_8_gram4_left : Option (Grid 12) := box12415_8_gram4_leftRows.map Grid.ofRows
private theorem box12415_8_gram4_left_eq : splitChild? row12415Orientation.signs box12415_8_gram4_run0 0 0 1 5 (71010625505894) false = box12415_8_gram4_left := by decide +kernel

private def box12415_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram4_run0 0 0 1 5 (71010625505894) true).map Grid.toRows)
private def box12415_8_gram4_right : Option (Grid 12) := box12415_8_gram4_rightRows.map Grid.ofRows
private theorem box12415_8_gram4_right_eq : splitChild? row12415Orientation.signs box12415_8_gram4_run0 0 0 1 5 (71010625505894) true = box12415_8_gram4_right := by decide +kernel

private def box12415_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram4_left.bind (run row12415Orientation.signs 30 0x51b8b1a8b59881a5a8b498b498a4b5a495a4a894b194b584b184817381434391a541934184b971a58795a875987595a491a451a4a1549154a571a541))).map Grid.toRows)
private def box12415_8_gram5_run0 : Option (Grid 12) := box12415_8_gram5_run0Rows.map Grid.ofRows
private theorem box12415_8_gram5_run0_eq : (box12415_8_gram4_left.bind (run row12415Orientation.signs 30 0x51b8b1a8b59881a5a8b498b498a4b5a495a4a894b194b584b184817381434391a541934184b971a58795a875987595a491a451a4a1549154a571a541)) = box12415_8_gram5_run0 := by decide +kernel

private theorem box12415_8_gram5_run : box12415_8_gram4_left.bind (run row12415Orientation.signs 30 0x51b8b1a8b59881a5a8b498b498a4b5a495a4a894b194b584b184817381434391a541934184b971a58795a875987595a491a451a4a1549154a571a541) = box12415_8_gram5_run0 :=
  box12415_8_gram5_run0_eq

def box12415_8_gram5 : Tree 12 := .close 30 0x51b8b1a8b59881a5a8b498b498a4b5a495a4a894b194b584b184817381434391a541934184b971a58795a875987595a491a451a4a1549154a571a541
private theorem box12415_8_gram5_checked : box12415_8_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box12415_8_gram5_run (by decide +kernel)

private def box12415_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram4_right.bind (run row12415Orientation.signs 1 0x4251))).map Grid.toRows)
private def box12415_8_gram6_run0 : Option (Grid 12) := box12415_8_gram6_run0Rows.map Grid.ofRows
private theorem box12415_8_gram6_run0_eq : (box12415_8_gram4_right.bind (run row12415Orientation.signs 1 0x4251)) = box12415_8_gram6_run0 := by decide +kernel

private theorem box12415_8_gram6_run : box12415_8_gram4_right.bind (run row12415Orientation.signs 1 0x4251) = box12415_8_gram6_run0 :=
  box12415_8_gram6_run0_eq

private def box12415_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram6_run0 0 0 3 5 (-91561698861648) false).map Grid.toRows)
private def box12415_8_gram6_left : Option (Grid 12) := box12415_8_gram6_leftRows.map Grid.ofRows
private theorem box12415_8_gram6_left_eq : splitChild? row12415Orientation.signs box12415_8_gram6_run0 0 0 3 5 (-91561698861648) false = box12415_8_gram6_left := by decide +kernel

private def box12415_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram6_run0 0 0 3 5 (-91561698861648) true).map Grid.toRows)
private def box12415_8_gram6_right : Option (Grid 12) := box12415_8_gram6_rightRows.map Grid.ofRows
private theorem box12415_8_gram6_right_eq : splitChild? row12415Orientation.signs box12415_8_gram6_run0 0 0 3 5 (-91561698861648) true = box12415_8_gram6_right := by decide +kernel

private def box12415_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram6_left.bind (run row12415Orientation.signs 32 0x76a176212130321021a76187a2b6718676857285826586b4ba84a8738253b2438143a3726172713276a1a861a26142516521a3214321213061203210b4a97285ba84b384827382537132a871a861a261425143218170213061203210728586b465846084827381437032708182714251403143212130321084b9a8759875875342532153a543))).map Grid.toRows)
private def box12415_8_gram7_run0 : Option (Grid 12) := box12415_8_gram7_run0Rows.map Grid.ofRows
private theorem box12415_8_gram7_run0_eq : (box12415_8_gram6_left.bind (run row12415Orientation.signs 32 0x76a176212130321021a76187a2b6718676857285826586b4ba84a8738253b2438143a3726172713276a1a861a26142516521a3214321213061203210b4a97285ba84b384827382537132a871a861a261425143218170213061203210728586b465846084827381437032708182714251403143212130321084b9a8759875875342532153a543)) = box12415_8_gram7_run0 := by decide +kernel

private def box12415_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram7_run0.bind (run row12415Orientation.signs 32 0x76a176212130321021a76187a2b6718676857285826586b4ba84a8738253b2438143a3726172713276a1a861a26142516521a3214321213061203210b4a97285ba84b3848273))).map Grid.toRows)
private def box12415_8_gram7_run32 : Option (Grid 12) := box12415_8_gram7_run32Rows.map Grid.ofRows
private theorem box12415_8_gram7_run32_eq : (box12415_8_gram7_run0.bind (run row12415Orientation.signs 32 0x76a176212130321021a76187a2b6718676857285826586b4ba84a8738253b2438143a3726172713276a1a861a26142516521a3214321213061203210b4a97285ba84b3848273)) = box12415_8_gram7_run32 := by decide +kernel

private def box12415_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram7_run32.bind (run row12415Orientation.signs 3 0x76a176212130))).map Grid.toRows)
private def box12415_8_gram7_run64 : Option (Grid 12) := box12415_8_gram7_run64Rows.map Grid.ofRows
private theorem box12415_8_gram7_run64_eq : (box12415_8_gram7_run32.bind (run row12415Orientation.signs 3 0x76a176212130)) = box12415_8_gram7_run64 := by decide +kernel

private theorem box12415_8_gram7_run : box12415_8_gram6_left.bind (run row12415Orientation.signs 67 0x76a176212130321021a76187a2b6718676857285826586b4ba84a8738253b2438143a3726172713276a1a861a26142516521a3214321213061203210b4a97285ba84b384827382537132a871a861a261425143218170213061203210728586b465846084827381437032708182714251403143212130321084b9a8759875875342532153a543) = box12415_8_gram7_run64 :=
  run_from_eq row12415Orientation.signs 32 35 0x76a176212130321021a76187a2b6718676857285826586b4ba84a8738253b2438143a3726172713276a1a861a26142516521a3214321213061203210b4a97285ba84b384827382537132a871a861a261425143218170213061203210728586b465846084827381437032708182714251403143212130321084b9a8759875875342532153a543 box12415_8_gram7_run0_eq (run_from_eq row12415Orientation.signs 32 3 0x76a176212130321021a76187a2b6718676857285826586b4ba84a8738253b2438143a3726172713276a1a861a26142516521a3214321213061203210b4a97285ba84b3848273 box12415_8_gram7_run32_eq (box12415_8_gram7_run64_eq))

def box12415_8_gram7 : Tree 12 := .close 67 0x76a176212130321021a76187a2b6718676857285826586b4ba84a8738253b2438143a3726172713276a1a861a26142516521a3214321213061203210b4a97285ba84b384827382537132a871a861a261425143218170213061203210728586b465846084827381437032708182714251403143212130321084b9a8759875875342532153a543
private theorem box12415_8_gram7_checked : box12415_8_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12415_8_gram7_run (by decide +kernel)

private def box12415_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram6_right.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_8_gram8_run0 : Option (Grid 12) := box12415_8_gram8_run0Rows.map Grid.ofRows
private theorem box12415_8_gram8_run0_eq : (box12415_8_gram6_right.bind (run row12415Orientation.signs 1 0x8753)) = box12415_8_gram8_run0 := by decide +kernel

private theorem box12415_8_gram8_run : box12415_8_gram6_right.bind (run row12415Orientation.signs 1 0x8753) = box12415_8_gram8_run0 :=
  box12415_8_gram8_run0_eq

private def box12415_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram8_run0 0 0 1 5 (93238818459880) false).map Grid.toRows)
private def box12415_8_gram8_left : Option (Grid 12) := box12415_8_gram8_leftRows.map Grid.ofRows
private theorem box12415_8_gram8_left_eq : splitChild? row12415Orientation.signs box12415_8_gram8_run0 0 0 1 5 (93238818459880) false = box12415_8_gram8_left := by decide +kernel

private def box12415_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram8_run0 0 0 1 5 (93238818459880) true).map Grid.toRows)
private def box12415_8_gram8_right : Option (Grid 12) := box12415_8_gram8_rightRows.map Grid.ofRows
private theorem box12415_8_gram8_right_eq : splitChild? row12415Orientation.signs box12415_8_gram8_run0 0 0 1 5 (93238818459880) true = box12415_8_gram8_right := by decide +kernel

private def box12415_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram8_left.bind (run row12415Orientation.signs 32 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086a8b486b4ba94ba84b384b084a08460842154b06221304310a8b9b4a942b6b286a08698b486b4ba94ba846584608482714031324021304310a8b9b4a998b4ba84814342514031324021304310a8b984b9a8759875a37598b495a4a54140313240431084b9987595a491a4a154a5714031431091546154715342514051a5415031))).map Grid.toRows)
private def box12415_8_gram9_run0 : Option (Grid 12) := box12415_8_gram9_run0Rows.map Grid.ofRows
private theorem box12415_8_gram9_run0_eq : (box12415_8_gram8_left.bind (run row12415Orientation.signs 32 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086a8b486b4ba94ba84b384b084a08460842154b06221304310a8b9b4a942b6b286a08698b486b4ba94ba846584608482714031324021304310a8b9b4a998b4ba84814342514031324021304310a8b984b9a8759875a37598b495a4a54140313240431084b9987595a491a4a154a5714031431091546154715342514051a5415031)) = box12415_8_gram9_run0 := by decide +kernel

private def box12415_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram9_run0.bind (run row12415Orientation.signs 32 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086a8b486b4ba94ba84b384b084a08460842154b06221304310a8b9b4a942b6b286a08698b486b4ba94ba846584608482714031324021304310a8b9b4a998b4ba84))).map Grid.toRows)
private def box12415_8_gram9_run32 : Option (Grid 12) := box12415_8_gram9_run32Rows.map Grid.ofRows
private theorem box12415_8_gram9_run32_eq : (box12415_8_gram9_run0.bind (run row12415Orientation.signs 32 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086a8b486b4ba94ba84b384b084a08460842154b06221304310a8b9b4a942b6b286a08698b486b4ba94ba846584608482714031324021304310a8b9b4a998b4ba84)) = box12415_8_gram9_run32 := by decide +kernel

private def box12415_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram9_run32.bind (run row12415Orientation.signs 32 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086))).map Grid.toRows)
private def box12415_8_gram9_run64 : Option (Grid 12) := box12415_8_gram9_run64Rows.map Grid.ofRows
private theorem box12415_8_gram9_run64_eq : (box12415_8_gram9_run32.bind (run row12415Orientation.signs 32 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086)) = box12415_8_gram9_run64 := by decide +kernel

private def box12415_8_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram9_run64.bind (run row12415Orientation.signs 27 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a08672858265))).map Grid.toRows)
private def box12415_8_gram9_run96 : Option (Grid 12) := box12415_8_gram9_run96Rows.map Grid.ofRows
private theorem box12415_8_gram9_run96_eq : (box12415_8_gram9_run64.bind (run row12415Orientation.signs 27 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a08672858265)) = box12415_8_gram9_run96 := by decide +kernel

private theorem box12415_8_gram9_run : box12415_8_gram8_left.bind (run row12415Orientation.signs 123 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086a8b486b4ba94ba84b384b084a08460842154b06221304310a8b9b4a942b6b286a08698b486b4ba94ba846584608482714031324021304310a8b9b4a998b4ba84814342514031324021304310a8b984b9a8759875a37598b495a4a54140313240431084b9987595a491a4a154a5714031431091546154715342514051a5415031) = box12415_8_gram9_run96 :=
  run_from_eq row12415Orientation.signs 32 91 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086a8b486b4ba94ba84b384b084a08460842154b06221304310a8b9b4a942b6b286a08698b486b4ba94ba846584608482714031324021304310a8b9b4a998b4ba84814342514031324021304310a8b984b9a8759875a37598b495a4a54140313240431084b9987595a491a4a154a5714031431091546154715342514051a5415031 box12415_8_gram9_run0_eq (run_from_eq row12415Orientation.signs 32 59 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086a8b486b4ba94ba84b384b084a08460842154b06221304310a8b9b4a942b6b286a08698b486b4ba94ba846584608482714031324021304310a8b9b4a998b4ba84 box12415_8_gram9_run32_eq (run_from_eq row12415Orientation.signs 32 27 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086 box12415_8_gram9_run64_eq (box12415_8_gram9_run96_eq)))

def box12415_8_gram9 : Tree 12 := .close 123 0xa052a0425042a2b150a1a271a561b261425140316521b1302130a1206120b3104310321021bab1a861a840a8a2b642b6a086728582658165a8b486b4ba94b194ba84b384b184b084b24381438043b0624351425140316521b2a082a032a06180213043103210b4a964a861a840a8a2b642b6b286a086a8b486b4ba94ba84b384b084a08460842154b06221304310a8b9b4a942b6b286a08698b486b4ba94ba846584608482714031324021304310a8b9b4a998b4ba84814342514031324021304310a8b984b9a8759875a37598b495a4a54140313240431084b9987595a491a4a154a5714031431091546154715342514051a5415031
private theorem box12415_8_gram9_checked : box12415_8_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_8_gram9_run (by decide +kernel)

private def box12415_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram8_right.bind (run row12415Orientation.signs 32 0x32bab3a8a387a8b686b4a3b4ba94b384ba64b264a8738673a3726372b462634276a1a26142517621a32143212130612032102154b243a2614251432121306120321042b6b38463846084b243637242514031432121303210b384425143212130321021534251))).map Grid.toRows)
private def box12415_8_gram10_run0 : Option (Grid 12) := box12415_8_gram10_run0Rows.map Grid.ofRows
private theorem box12415_8_gram10_run0_eq : (box12415_8_gram8_right.bind (run row12415Orientation.signs 32 0x32bab3a8a387a8b686b4a3b4ba94b384ba64b264a8738673a3726372b462634276a1a26142517621a32143212130612032102154b243a2614251432121306120321042b6b38463846084b243637242514031432121303210b384425143212130321021534251)) = box12415_8_gram10_run0 := by decide +kernel

private def box12415_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram10_run0.bind (run row12415Orientation.signs 19 0x32bab3a8a387a8b686b4a3b4ba94b384ba64b264a8738673a3726372b462634276a1a2614251))).map Grid.toRows)
private def box12415_8_gram10_run32 : Option (Grid 12) := box12415_8_gram10_run32Rows.map Grid.ofRows
private theorem box12415_8_gram10_run32_eq : (box12415_8_gram10_run0.bind (run row12415Orientation.signs 19 0x32bab3a8a387a8b686b4a3b4ba94b384ba64b264a8738673a3726372b462634276a1a2614251)) = box12415_8_gram10_run32 := by decide +kernel

private theorem box12415_8_gram10_run : box12415_8_gram8_right.bind (run row12415Orientation.signs 51 0x32bab3a8a387a8b686b4a3b4ba94b384ba64b264a8738673a3726372b462634276a1a26142517621a32143212130612032102154b243a2614251432121306120321042b6b38463846084b243637242514031432121303210b384425143212130321021534251) = box12415_8_gram10_run32 :=
  run_from_eq row12415Orientation.signs 32 19 0x32bab3a8a387a8b686b4a3b4ba94b384ba64b264a8738673a3726372b462634276a1a26142517621a32143212130612032102154b243a2614251432121306120321042b6b38463846084b243637242514031432121303210b384425143212130321021534251 box12415_8_gram10_run0_eq (box12415_8_gram10_run32_eq)

def box12415_8_gram10 : Tree 12 := .close 51 0x32bab3a8a387a8b686b4a3b4ba94b384ba64b264a8738673a3726372b462634276a1a26142517621a32143212130612032102154b243a2614251432121306120321042b6b38463846084b243637242514031432121303210b384425143212130321021534251
private theorem box12415_8_gram10_checked : box12415_8_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box12415_8_gram10_run (by decide +kernel)

def box12415_8_gram8 : Tree 12 := .split 1 0x8753 1 5 (93238818459880) box12415_8_gram9 box12415_8_gram10
private theorem box12415_8_gram8_checked : box12415_8_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box12415_8_gram8_run box12415_8_gram8_left_eq box12415_8_gram8_right_eq box12415_8_gram9_checked box12415_8_gram10_checked

def box12415_8_gram6 : Tree 12 := .split 1 0x4251 3 5 (-91561698861648) box12415_8_gram7 box12415_8_gram8
private theorem box12415_8_gram6_checked : box12415_8_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_8_gram6_run box12415_8_gram6_left_eq box12415_8_gram6_right_eq box12415_8_gram7_checked box12415_8_gram8_checked

def box12415_8_gram4 : Tree 12 := .split 1 0x4253 1 5 (71010625505894) box12415_8_gram5 box12415_8_gram6
private theorem box12415_8_gram4_checked : box12415_8_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_8_gram4_run box12415_8_gram4_left_eq box12415_8_gram4_right_eq box12415_8_gram5_checked box12415_8_gram6_checked

private def box12415_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram3_right.bind (run row12415Orientation.signs 14 0x53878753538787535387875353878753538787535387875353878753))).map Grid.toRows)
private def box12415_8_gram11_run0 : Option (Grid 12) := box12415_8_gram11_run0Rows.map Grid.ofRows
private theorem box12415_8_gram11_run0_eq : (box12415_8_gram3_right.bind (run row12415Orientation.signs 14 0x53878753538787535387875353878753538787535387875353878753)) = box12415_8_gram11_run0 := by decide +kernel

private theorem box12415_8_gram11_run : box12415_8_gram3_right.bind (run row12415Orientation.signs 14 0x53878753538787535387875353878753538787535387875353878753) = box12415_8_gram11_run0 :=
  box12415_8_gram11_run0_eq

private def box12415_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram11_run0 0 0 1 5 (71634901499904) false).map Grid.toRows)
private def box12415_8_gram11_left : Option (Grid 12) := box12415_8_gram11_leftRows.map Grid.ofRows
private theorem box12415_8_gram11_left_eq : splitChild? row12415Orientation.signs box12415_8_gram11_run0 0 0 1 5 (71634901499904) false = box12415_8_gram11_left := by decide +kernel

private def box12415_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram11_run0 0 0 1 5 (71634901499904) true).map Grid.toRows)
private def box12415_8_gram11_right : Option (Grid 12) := box12415_8_gram11_rightRows.map Grid.ofRows
private theorem box12415_8_gram11_right_eq : splitChild? row12415Orientation.signs box12415_8_gram11_run0 0 0 1 5 (71634901499904) true = box12415_8_gram11_right := by decide +kernel

private def box12415_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram11_left.bind (run row12415Orientation.signs 8 0x953193a5a375937595a49154a571a541))).map Grid.toRows)
private def box12415_8_gram12_run0 : Option (Grid 12) := box12415_8_gram12_run0Rows.map Grid.ofRows
private theorem box12415_8_gram12_run0_eq : (box12415_8_gram11_left.bind (run row12415Orientation.signs 8 0x953193a5a375937595a49154a571a541)) = box12415_8_gram12_run0 := by decide +kernel

private theorem box12415_8_gram12_run : box12415_8_gram11_left.bind (run row12415Orientation.signs 8 0x953193a5a375937595a49154a571a541) = box12415_8_gram12_run0 :=
  box12415_8_gram12_run0_eq

def box12415_8_gram12 : Tree 12 := .close 8 0x953193a5a375937595a49154a571a541
private theorem box12415_8_gram12_checked : box12415_8_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box12415_8_gram12_run (by decide +kernel)

private def box12415_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram11_right.bind (run row12415Orientation.signs 11 0x60844031213053873270917581758753715370535031))).map Grid.toRows)
private def box12415_8_gram13_run0 : Option (Grid 12) := box12415_8_gram13_run0Rows.map Grid.ofRows
private theorem box12415_8_gram13_run0_eq : (box12415_8_gram11_right.bind (run row12415Orientation.signs 11 0x60844031213053873270917581758753715370535031)) = box12415_8_gram13_run0 := by decide +kernel

private theorem box12415_8_gram13_run : box12415_8_gram11_right.bind (run row12415Orientation.signs 11 0x60844031213053873270917581758753715370535031) = box12415_8_gram13_run0 :=
  box12415_8_gram13_run0_eq

private def box12415_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram13_run0 0 0 1 5 (93550956456885) false).map Grid.toRows)
private def box12415_8_gram13_left : Option (Grid 12) := box12415_8_gram13_leftRows.map Grid.ofRows
private theorem box12415_8_gram13_left_eq : splitChild? row12415Orientation.signs box12415_8_gram13_run0 0 0 1 5 (93550956456885) false = box12415_8_gram13_left := by decide +kernel

private def box12415_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram13_run0 0 0 1 5 (93550956456885) true).map Grid.toRows)
private def box12415_8_gram13_right : Option (Grid 12) := box12415_8_gram13_rightRows.map Grid.ofRows
private theorem box12415_8_gram13_right_eq : splitChild? row12415Orientation.signs box12415_8_gram13_run0 0 0 1 5 (93550956456885) true = box12415_8_gram13_right := by decide +kernel

private def box12415_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram13_left.bind (run row12415Orientation.signs 32 0x209792b6b2a672a6b28597a4ba84b5937453a871a271927182719751965193514351904184314031762165216150215065204310b3987495a8759875937595a491a46184a154718381537053a5714051a5415031))).map Grid.toRows)
private def box12415_8_gram14_run0 : Option (Grid 12) := box12415_8_gram14_run0Rows.map Grid.ofRows
private theorem box12415_8_gram14_run0_eq : (box12415_8_gram13_left.bind (run row12415Orientation.signs 32 0x209792b6b2a672a6b28597a4ba84b5937453a871a271927182719751965193514351904184314031762165216150215065204310b3987495a8759875937595a491a46184a154718381537053a5714051a5415031)) = box12415_8_gram14_run0 := by decide +kernel

private def box12415_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram14_run0.bind (run row12415Orientation.signs 10 0x209792b6b2a672a6b28597a4ba84b5937453a871))).map Grid.toRows)
private def box12415_8_gram14_run32 : Option (Grid 12) := box12415_8_gram14_run32Rows.map Grid.ofRows
private theorem box12415_8_gram14_run32_eq : (box12415_8_gram14_run0.bind (run row12415Orientation.signs 10 0x209792b6b2a672a6b28597a4ba84b5937453a871)) = box12415_8_gram14_run32 := by decide +kernel

private theorem box12415_8_gram14_run : box12415_8_gram13_left.bind (run row12415Orientation.signs 42 0x209792b6b2a672a6b28597a4ba84b5937453a871a271927182719751965193514351904184314031762165216150215065204310b3987495a8759875937595a491a46184a154718381537053a5714051a5415031) = box12415_8_gram14_run32 :=
  run_from_eq row12415Orientation.signs 32 10 0x209792b6b2a672a6b28597a4ba84b5937453a871a271927182719751965193514351904184314031762165216150215065204310b3987495a8759875937595a491a46184a154718381537053a5714051a5415031 box12415_8_gram14_run0_eq (box12415_8_gram14_run32_eq)

def box12415_8_gram14 : Tree 12 := .close 42 0x209792b6b2a672a6b28597a4ba84b5937453a871a271927182719751965193514351904184314031762165216150215065204310b3987495a8759875937595a491a46184a154718381537053a5714051a5415031
private theorem box12415_8_gram14_checked : box12415_8_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box12415_8_gram14_run (by decide +kernel)

private def box12415_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram13_right.bind (run row12415Orientation.signs 32 0xa761762121306120321061a821a7a2b6b2a6728586b4ba84b284845382534253b24376a1a871a2718271435142514321213061203210b3989375a154718381532153a5714251))).map Grid.toRows)
private def box12415_8_gram15_run0 : Option (Grid 12) := box12415_8_gram15_run0Rows.map Grid.ofRows
private theorem box12415_8_gram15_run0_eq : (box12415_8_gram13_right.bind (run row12415Orientation.signs 32 0xa761762121306120321061a821a7a2b6b2a6728586b4ba84b284845382534253b24376a1a871a2718271435142514321213061203210b3989375a154718381532153a5714251)) = box12415_8_gram15_run0 := by decide +kernel

private def box12415_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram15_run0.bind (run row12415Orientation.signs 3 0xa76176212130))).map Grid.toRows)
private def box12415_8_gram15_run32 : Option (Grid 12) := box12415_8_gram15_run32Rows.map Grid.ofRows
private theorem box12415_8_gram15_run32_eq : (box12415_8_gram15_run0.bind (run row12415Orientation.signs 3 0xa76176212130)) = box12415_8_gram15_run32 := by decide +kernel

private theorem box12415_8_gram15_run : box12415_8_gram13_right.bind (run row12415Orientation.signs 35 0xa761762121306120321061a821a7a2b6b2a6728586b4ba84b284845382534253b24376a1a871a2718271435142514321213061203210b3989375a154718381532153a5714251) = box12415_8_gram15_run32 :=
  run_from_eq row12415Orientation.signs 32 3 0xa761762121306120321061a821a7a2b6b2a6728586b4ba84b284845382534253b24376a1a871a2718271435142514321213061203210b3989375a154718381532153a5714251 box12415_8_gram15_run0_eq (box12415_8_gram15_run32_eq)

def box12415_8_gram15 : Tree 12 := .close 35 0xa761762121306120321061a821a7a2b6b2a6728586b4ba84b284845382534253b24376a1a871a2718271435142514321213061203210b3989375a154718381532153a5714251
private theorem box12415_8_gram15_checked : box12415_8_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box12415_8_gram15_run (by decide +kernel)

def box12415_8_gram13 : Tree 12 := .split 11 0x60844031213053873270917581758753715370535031 1 5 (93550956456885) box12415_8_gram14 box12415_8_gram15
private theorem box12415_8_gram13_checked : box12415_8_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box12415_8_gram13_run box12415_8_gram13_left_eq box12415_8_gram13_right_eq box12415_8_gram14_checked box12415_8_gram15_checked

def box12415_8_gram11 : Tree 12 := .split 14 0x53878753538787535387875353878753538787535387875353878753 1 5 (71634901499904) box12415_8_gram12 box12415_8_gram13
private theorem box12415_8_gram11_checked : box12415_8_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box12415_8_gram11_run box12415_8_gram11_left_eq box12415_8_gram11_right_eq box12415_8_gram12_checked box12415_8_gram13_checked

def box12415_8_gram3 : Tree 12 := .split 5 0xb4a998b486b4ba94ba64 3 5 (-68451477373796) box12415_8_gram4 box12415_8_gram11
private theorem box12415_8_gram3_checked : box12415_8_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12415_8_gram3_run box12415_8_gram3_left_eq box12415_8_gram3_right_eq box12415_8_gram4_checked box12415_8_gram11_checked

private def box12415_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram2_right.bind (run row12415Orientation.signs 9 0x2130321051722130321021303210217586b4))).map Grid.toRows)
private def box12415_8_gram16_run0 : Option (Grid 12) := box12415_8_gram16_run0Rows.map Grid.ofRows
private theorem box12415_8_gram16_run0_eq : (box12415_8_gram2_right.bind (run row12415Orientation.signs 9 0x2130321051722130321021303210217586b4)) = box12415_8_gram16_run0 := by decide +kernel

private theorem box12415_8_gram16_run : box12415_8_gram2_right.bind (run row12415Orientation.signs 9 0x2130321051722130321021303210217586b4) = box12415_8_gram16_run0 :=
  box12415_8_gram16_run0_eq

private def box12415_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram16_run0 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box12415_8_gram16_left : Option (Grid 12) := box12415_8_gram16_leftRows.map Grid.ofRows
private theorem box12415_8_gram16_left_eq : splitChild? row12415Orientation.signs box12415_8_gram16_run0 0 0 3 5 (-68451477373796) false = box12415_8_gram16_left := by decide +kernel

private def box12415_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_8_gram16_run0 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box12415_8_gram16_right : Option (Grid 12) := box12415_8_gram16_rightRows.map Grid.ofRows
private theorem box12415_8_gram16_right_eq : splitChild? row12415Orientation.signs box12415_8_gram16_run0 0 0 3 5 (-68451477373796) true = box12415_8_gram16_right := by decide +kernel

private def box12415_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram16_left.bind (run row12415Orientation.signs 11 0x51424261425121306120321060842153513232514031))).map Grid.toRows)
private def box12415_8_gram17_run0 : Option (Grid 12) := box12415_8_gram17_run0Rows.map Grid.ofRows
private theorem box12415_8_gram17_run0_eq : (box12415_8_gram16_left.bind (run row12415Orientation.signs 11 0x51424261425121306120321060842153513232514031)) = box12415_8_gram17_run0 := by decide +kernel

private theorem box12415_8_gram17_run : box12415_8_gram16_left.bind (run row12415Orientation.signs 11 0x51424261425121306120321060842153513232514031) = box12415_8_gram17_run0 :=
  box12415_8_gram17_run0_eq

def box12415_8_gram17 : Tree 12 := .close 11 0x51424261425121306120321060842153513232514031
private theorem box12415_8_gram17_checked : box12415_8_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box12415_8_gram17_run (by decide +kernel)

private def box12415_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_8_gram16_right.bind (run row12415Orientation.signs 27 0x653263516541632121306320612032105387618460848073875381532153513270327081213032105387875381532153538787534031))).map Grid.toRows)
private def box12415_8_gram18_run0 : Option (Grid 12) := box12415_8_gram18_run0Rows.map Grid.ofRows
private theorem box12415_8_gram18_run0_eq : (box12415_8_gram16_right.bind (run row12415Orientation.signs 27 0x653263516541632121306320612032105387618460848073875381532153513270327081213032105387875381532153538787534031)) = box12415_8_gram18_run0 := by decide +kernel

private theorem box12415_8_gram18_run : box12415_8_gram16_right.bind (run row12415Orientation.signs 27 0x653263516541632121306320612032105387618460848073875381532153513270327081213032105387875381532153538787534031) = box12415_8_gram18_run0 :=
  box12415_8_gram18_run0_eq

def box12415_8_gram18 : Tree 12 := .close 27 0x653263516541632121306320612032105387618460848073875381532153513270327081213032105387875381532153538787534031
private theorem box12415_8_gram18_checked : box12415_8_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box12415_8_gram18_run (by decide +kernel)

def box12415_8_gram16 : Tree 12 := .split 9 0x2130321051722130321021303210217586b4 3 5 (-68451477373796) box12415_8_gram17 box12415_8_gram18
private theorem box12415_8_gram16_checked : box12415_8_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12415_8_gram16_run box12415_8_gram16_left_eq box12415_8_gram16_right_eq box12415_8_gram17_checked box12415_8_gram18_checked

def box12415_8_gram2 : Tree 12 := .split 28 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba949384ba6486b9b4a9987598b4ba648753 1 5 (115467011413866) box12415_8_gram3 box12415_8_gram16
private theorem box12415_8_gram2_checked : box12415_8_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_8_gram2_run box12415_8_gram2_left_eq box12415_8_gram2_right_eq box12415_8_gram3_checked box12415_8_gram16_checked

def box12415_8_gram0 : Tree 12 := .split 27 0x96baba94b4a9ba94ba642130b4a9ba94ba643270b4a9ba94b4a9ba94ba64b4a9a276ba94ba6481434381b4a9ba648143b4a992a761a4 3 5 (-114671920349500) box12415_8_gram1 box12415_8_gram2
private theorem box12415_8_gram0_checked : box12415_8_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_8_start = true :=
  Tree.checkToFrom_split_eq box12415_8_gram0_run box12415_8_gram0_left_eq box12415_8_gram0_right_eq box12415_8_gram1_checked box12415_8_gram2_checked

def box12415_8 : CoherenceTree 12 := .box box12415_8_gram0

theorem box12415_8_checked : box12415_8.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12415_8_gram0)
    box12415_8_start_eq box12415_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
