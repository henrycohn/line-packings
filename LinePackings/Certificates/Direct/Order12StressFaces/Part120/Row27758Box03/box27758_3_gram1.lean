module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.Bounds

/-! # Gram checks for row 27758 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_3_gram1_run : box27758_3_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram0_left

private def box27758_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram0_left 0 0 1 9 (126192800193955) false).map Grid.toRows)
private def box27758_3_gram1_left : Option (Grid 12) := box27758_3_gram1_leftRows.map Grid.ofRows
private theorem box27758_3_gram1_left_eq : splitChild? row27758Orientation.signs box27758_3_gram0_left 0 0 1 9 (126192800193955) false = box27758_3_gram1_left := by decide +kernel

private def box27758_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram0_left 0 0 1 9 (126192800193955) true).map Grid.toRows)
private def box27758_3_gram1_right : Option (Grid 12) := box27758_3_gram1_rightRows.map Grid.ofRows
private theorem box27758_3_gram1_right_eq : splitChild? row27758Orientation.signs box27758_3_gram0_left 0 0 1 9 (126192800193955) true = box27758_3_gram1_right := by decide +kernel

private def box27758_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram1_left.bind (run row27758Orientation.signs 12 0x905370629540609490539540905395407694619450919741))).map Grid.toRows)
private def box27758_3_gram2_run0 : Option (Grid 12) := box27758_3_gram2_run0Rows.map Grid.ofRows
private theorem box27758_3_gram2_run0_eq : (box27758_3_gram1_left.bind (run row27758Orientation.signs 12 0x905370629540609490539540905395407694619450919741)) = box27758_3_gram2_run0 := by decide +kernel

private theorem box27758_3_gram2_run : box27758_3_gram1_left.bind (run row27758Orientation.signs 12 0x905370629540609490539540905395407694619450919741) = box27758_3_gram2_run0 :=
  box27758_3_gram2_run0_eq

private def box27758_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram2_run0 0 0 4 6 (-159321850168625) false).map Grid.toRows)
private def box27758_3_gram2_left : Option (Grid 12) := box27758_3_gram2_leftRows.map Grid.ofRows
private theorem box27758_3_gram2_left_eq : splitChild? row27758Orientation.signs box27758_3_gram2_run0 0 0 4 6 (-159321850168625) false = box27758_3_gram2_left := by decide +kernel

private def box27758_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram2_run0 0 0 4 6 (-159321850168625) true).map Grid.toRows)
private def box27758_3_gram2_right : Option (Grid 12) := box27758_3_gram2_rightRows.map Grid.ofRows
private theorem box27758_3_gram2_right_eq : splitChild? row27758Orientation.signs box27758_3_gram2_run0 0 0 4 6 (-159321850168625) true = box27758_3_gram2_right := by decide +kernel

private def box27758_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram2_left.bind (run row27758Orientation.signs 9 0x706270919165769465946094976461546540))).map Grid.toRows)
private def box27758_3_gram3_run0 : Option (Grid 12) := box27758_3_gram3_run0Rows.map Grid.ofRows
private theorem box27758_3_gram3_run0_eq : (box27758_3_gram2_left.bind (run row27758Orientation.signs 9 0x706270919165769465946094976461546540)) = box27758_3_gram3_run0 := by decide +kernel

private theorem box27758_3_gram3_run : box27758_3_gram2_left.bind (run row27758Orientation.signs 9 0x706270919165769465946094976461546540) = box27758_3_gram3_run0 :=
  box27758_3_gram3_run0_eq

def box27758_3_gram3 : Tree 12 := .close 9 0x706270919165769465946094976461546540
private theorem box27758_3_gram3_checked : box27758_3_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram3_run (by decide +kernel)

private def box27758_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram2_right.bind (run row27758Orientation.signs 8 0x97409710705470627590769460949764))).map Grid.toRows)
private def box27758_3_gram4_run0 : Option (Grid 12) := box27758_3_gram4_run0Rows.map Grid.ofRows
private theorem box27758_3_gram4_run0_eq : (box27758_3_gram2_right.bind (run row27758Orientation.signs 8 0x97409710705470627590769460949764)) = box27758_3_gram4_run0 := by decide +kernel

private theorem box27758_3_gram4_run : box27758_3_gram2_right.bind (run row27758Orientation.signs 8 0x97409710705470627590769460949764) = box27758_3_gram4_run0 :=
  box27758_3_gram4_run0_eq

def box27758_3_gram4 : Tree 12 := .close 8 0x97409710705470627590769460949764
private theorem box27758_3_gram4_checked : box27758_3_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram4_run (by decide +kernel)

def box27758_3_gram2 : Tree 12 := .split 12 0x905370629540609490539540905395407694619450919741 4 6 (-159321850168625) box27758_3_gram3 box27758_3_gram4
private theorem box27758_3_gram2_checked : box27758_3_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram2_run box27758_3_gram2_left_eq box27758_3_gram2_right_eq box27758_3_gram3_checked box27758_3_gram4_checked

private theorem box27758_3_gram5_run : box27758_3_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram1_right

private def box27758_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram1_right 0 0 4 6 (-159321850168625) false).map Grid.toRows)
private def box27758_3_gram5_left : Option (Grid 12) := box27758_3_gram5_leftRows.map Grid.ofRows
private theorem box27758_3_gram5_left_eq : splitChild? row27758Orientation.signs box27758_3_gram1_right 0 0 4 6 (-159321850168625) false = box27758_3_gram5_left := by decide +kernel

private def box27758_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram1_right 0 0 4 6 (-159321850168625) true).map Grid.toRows)
private def box27758_3_gram5_right : Option (Grid 12) := box27758_3_gram5_rightRows.map Grid.ofRows
private theorem box27758_3_gram5_right_eq : splitChild? row27758Orientation.signs box27758_3_gram1_right 0 0 4 6 (-159321850168625) true = box27758_3_gram5_right := by decide +kernel

private def box27758_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram5_left.bind (run row27758Orientation.signs 5 0x9764a154a46576946594))).map Grid.toRows)
private def box27758_3_gram6_run0 : Option (Grid 12) := box27758_3_gram6_run0Rows.map Grid.ofRows
private theorem box27758_3_gram6_run0_eq : (box27758_3_gram5_left.bind (run row27758Orientation.signs 5 0x9764a154a46576946594)) = box27758_3_gram6_run0 := by decide +kernel

private theorem box27758_3_gram6_run : box27758_3_gram5_left.bind (run row27758Orientation.signs 5 0x9764a154a46576946594) = box27758_3_gram6_run0 :=
  box27758_3_gram6_run0_eq

private def box27758_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram6_run0 0 0 1 9 (165729213480100) false).map Grid.toRows)
private def box27758_3_gram6_left : Option (Grid 12) := box27758_3_gram6_leftRows.map Grid.ofRows
private theorem box27758_3_gram6_left_eq : splitChild? row27758Orientation.signs box27758_3_gram6_run0 0 0 1 9 (165729213480100) false = box27758_3_gram6_left := by decide +kernel

private def box27758_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram6_run0 0 0 1 9 (165729213480100) true).map Grid.toRows)
private def box27758_3_gram6_right : Option (Grid 12) := box27758_3_gram6_rightRows.map Grid.ofRows
private theorem box27758_3_gram6_right_eq : splitChild? row27758Orientation.signs box27758_3_gram6_run0 0 0 1 9 (165729213480100) true = box27758_3_gram6_right := by decide +kernel

private def box27758_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram6_left.bind (run row27758Orientation.signs 12 0x85bab563b6715361a8418541639565946194b18481939541))).map Grid.toRows)
private def box27758_3_gram7_run0 : Option (Grid 12) := box27758_3_gram7_run0Rows.map Grid.ofRows
private theorem box27758_3_gram7_run0_eq : (box27758_3_gram6_left.bind (run row27758Orientation.signs 12 0x85bab563b6715361a8418541639565946194b18481939541)) = box27758_3_gram7_run0 := by decide +kernel

private theorem box27758_3_gram7_run : box27758_3_gram6_left.bind (run row27758Orientation.signs 12 0x85bab563b6715361a8418541639565946194b18481939541) = box27758_3_gram7_run0 :=
  box27758_3_gram7_run0_eq

def box27758_3_gram7 : Tree 12 := .close 12 0x85bab563b6715361a8418541639565946194b18481939541
private theorem box27758_3_gram7_checked : box27758_3_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram7_run (by decide +kernel)

private def box27758_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram6_right.bind (run row27758Orientation.signs 32 0x70547062508140818451805185ba759460945074b56370624081b67153617590849097406120b1a5b1a460945094a184b56370624081a84180318490a465a165659461946094819380938043439195419031))).map Grid.toRows)
private def box27758_3_gram8_run0 : Option (Grid 12) := box27758_3_gram8_run0Rows.map Grid.ofRows
private theorem box27758_3_gram8_run0_eq : (box27758_3_gram6_right.bind (run row27758Orientation.signs 32 0x70547062508140818451805185ba759460945074b56370624081b67153617590849097406120b1a5b1a460945094a184b56370624081a84180318490a465a165659461946094819380938043439195419031)) = box27758_3_gram8_run0 := by decide +kernel

private def box27758_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram8_run0.bind (run row27758Orientation.signs 9 0x70547062508140818451805185ba75946094))).map Grid.toRows)
private def box27758_3_gram8_run32 : Option (Grid 12) := box27758_3_gram8_run32Rows.map Grid.ofRows
private theorem box27758_3_gram8_run32_eq : (box27758_3_gram8_run0.bind (run row27758Orientation.signs 9 0x70547062508140818451805185ba75946094)) = box27758_3_gram8_run32 := by decide +kernel

private theorem box27758_3_gram8_run : box27758_3_gram6_right.bind (run row27758Orientation.signs 41 0x70547062508140818451805185ba759460945074b56370624081b67153617590849097406120b1a5b1a460945094a184b56370624081a84180318490a465a165659461946094819380938043439195419031) = box27758_3_gram8_run32 :=
  run_from_eq row27758Orientation.signs 32 9 0x70547062508140818451805185ba759460945074b56370624081b67153617590849097406120b1a5b1a460945094a184b56370624081a84180318490a465a165659461946094819380938043439195419031 box27758_3_gram8_run0_eq (box27758_3_gram8_run32_eq)

def box27758_3_gram8 : Tree 12 := .close 41 0x70547062508140818451805185ba759460945074b56370624081b67153617590849097406120b1a5b1a460945094a184b56370624081a84180318490a465a165659461946094819380938043439195419031
private theorem box27758_3_gram8_checked : box27758_3_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram8_run (by decide +kernel)

def box27758_3_gram6 : Tree 12 := .split 5 0x9764a154a46576946594 1 9 (165729213480100) box27758_3_gram7 box27758_3_gram8
private theorem box27758_3_gram6_checked : box27758_3_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram6_run box27758_3_gram6_left_eq box27758_3_gram6_right_eq box27758_3_gram7_checked box27758_3_gram8_checked

private theorem box27758_3_gram9_run : box27758_3_gram5_right.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram5_right :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram5_right

private def box27758_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram5_right 0 0 1 9 (165729213480100) false).map Grid.toRows)
private def box27758_3_gram9_left : Option (Grid 12) := box27758_3_gram9_leftRows.map Grid.ofRows
private theorem box27758_3_gram9_left_eq : splitChild? row27758Orientation.signs box27758_3_gram5_right 0 0 1 9 (165729213480100) false = box27758_3_gram9_left := by decide +kernel

private def box27758_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram5_right 0 0 1 9 (165729213480100) true).map Grid.toRows)
private def box27758_3_gram9_right : Option (Grid 12) := box27758_3_gram9_rightRows.map Grid.ofRows
private theorem box27758_3_gram9_right_eq : splitChild? row27758Orientation.signs box27758_3_gram5_right 0 0 1 9 (165729213480100) true = box27758_3_gram9_right := by decide +kernel

private def box27758_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram9_left.bind (run row27758Orientation.signs 12 0x403173814381708187416194609481938043439180919031))).map Grid.toRows)
private def box27758_3_gram10_run0 : Option (Grid 12) := box27758_3_gram10_run0Rows.map Grid.ofRows
private theorem box27758_3_gram10_run0_eq : (box27758_3_gram9_left.bind (run row27758Orientation.signs 12 0x403173814381708187416194609481938043439180919031)) = box27758_3_gram10_run0 := by decide +kernel

private theorem box27758_3_gram10_run : box27758_3_gram9_left.bind (run row27758Orientation.signs 12 0x403173814381708187416194609481938043439180919031) = box27758_3_gram10_run0 :=
  box27758_3_gram10_run0_eq

private def box27758_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram10_run0 0 0 4 6 (-136349961869815) false).map Grid.toRows)
private def box27758_3_gram10_left : Option (Grid 12) := box27758_3_gram10_leftRows.map Grid.ofRows
private theorem box27758_3_gram10_left_eq : splitChild? row27758Orientation.signs box27758_3_gram10_run0 0 0 4 6 (-136349961869815) false = box27758_3_gram10_left := by decide +kernel

private def box27758_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram10_run0 0 0 4 6 (-136349961869815) true).map Grid.toRows)
private def box27758_3_gram10_right : Option (Grid 12) := box27758_3_gram10_rightRows.map Grid.ofRows
private theorem box27758_3_gram10_right_eq : splitChild? row27758Orientation.signs box27758_3_gram10_run0 0 0 4 6 (-136349961869815) true = box27758_3_gram10_right := by decide +kernel

private def box27758_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram10_left.bind (run row27758Orientation.signs 20 0x70627081807187417641719061709710871060727062764197407620619460949764607270627641))).map Grid.toRows)
private def box27758_3_gram11_run0 : Option (Grid 12) := box27758_3_gram11_run0Rows.map Grid.ofRows
private theorem box27758_3_gram11_run0_eq : (box27758_3_gram10_left.bind (run row27758Orientation.signs 20 0x70627081807187417641719061709710871060727062764197407620619460949764607270627641)) = box27758_3_gram11_run0 := by decide +kernel

private theorem box27758_3_gram11_run : box27758_3_gram10_left.bind (run row27758Orientation.signs 20 0x70627081807187417641719061709710871060727062764197407620619460949764607270627641) = box27758_3_gram11_run0 :=
  box27758_3_gram11_run0_eq

def box27758_3_gram11 : Tree 12 := .close 20 0x70627081807187417641719061709710871060727062764197407620619460949764607270627641
private theorem box27758_3_gram11_checked : box27758_3_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram11_run (by decide +kernel)

private theorem box27758_3_gram12_run : box27758_3_gram10_right.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram10_right :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram10_right

private def box27758_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram10_right 0 0 1 9 (145961006837027) false).map Grid.toRows)
private def box27758_3_gram12_left : Option (Grid 12) := box27758_3_gram12_leftRows.map Grid.ofRows
private theorem box27758_3_gram12_left_eq : splitChild? row27758Orientation.signs box27758_3_gram10_right 0 0 1 9 (145961006837027) false = box27758_3_gram12_left := by decide +kernel

private def box27758_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram10_right 0 0 1 9 (145961006837027) true).map Grid.toRows)
private def box27758_3_gram12_right : Option (Grid 12) := box27758_3_gram12_rightRows.map Grid.ofRows
private theorem box27758_3_gram12_right_eq : splitChild? row27758Orientation.signs box27758_3_gram10_right 0 0 1 9 (145961006837027) true = box27758_3_gram12_right := by decide +kernel

private def box27758_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram12_left.bind (run row27758Orientation.signs 11 0x40966094607270818741764161948193804343919031))).map Grid.toRows)
private def box27758_3_gram13_run0 : Option (Grid 12) := box27758_3_gram13_run0Rows.map Grid.ofRows
private theorem box27758_3_gram13_run0_eq : (box27758_3_gram12_left.bind (run row27758Orientation.signs 11 0x40966094607270818741764161948193804343919031)) = box27758_3_gram13_run0 := by decide +kernel

private theorem box27758_3_gram13_run : box27758_3_gram12_left.bind (run row27758Orientation.signs 11 0x40966094607270818741764161948193804343919031) = box27758_3_gram13_run0 :=
  box27758_3_gram13_run0_eq

def box27758_3_gram13 : Tree 12 := .close 11 0x40966094607270818741764161948193804343919031
private theorem box27758_3_gram13_checked : box27758_3_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram13_run (by decide +kernel)

private def box27758_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram12_right.bind (run row27758Orientation.signs 32 0x80b5b0855084b07470647054b593b07370625081756173617621b980b480218085bab398a895b095b593b083408182718761826185418490b98086407620b39882b76094b9846543706240818761534176218490b4802160762060947354b083b072438170814081803184906194819380434391509195419031))).map Grid.toRows)
private def box27758_3_gram14_run0 : Option (Grid 12) := box27758_3_gram14_run0Rows.map Grid.ofRows
private theorem box27758_3_gram14_run0_eq : (box27758_3_gram12_right.bind (run row27758Orientation.signs 32 0x80b5b0855084b07470647054b593b07370625081756173617621b980b480218085bab398a895b095b593b083408182718761826185418490b98086407620b39882b76094b9846543706240818761534176218490b4802160762060947354b083b072438170814081803184906194819380434391509195419031)) = box27758_3_gram14_run0 := by decide +kernel

private def box27758_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram14_run0.bind (run row27758Orientation.signs 29 0x80b5b0855084b07470647054b593b07370625081756173617621b980b480218085bab398a895b095b593b083408182718761826185418490b980))).map Grid.toRows)
private def box27758_3_gram14_run32 : Option (Grid 12) := box27758_3_gram14_run32Rows.map Grid.ofRows
private theorem box27758_3_gram14_run32_eq : (box27758_3_gram14_run0.bind (run row27758Orientation.signs 29 0x80b5b0855084b07470647054b593b07370625081756173617621b980b480218085bab398a895b095b593b083408182718761826185418490b980)) = box27758_3_gram14_run32 := by decide +kernel

private theorem box27758_3_gram14_run : box27758_3_gram12_right.bind (run row27758Orientation.signs 61 0x80b5b0855084b07470647054b593b07370625081756173617621b980b480218085bab398a895b095b593b083408182718761826185418490b98086407620b39882b76094b9846543706240818761534176218490b4802160762060947354b083b072438170814081803184906194819380434391509195419031) = box27758_3_gram14_run32 :=
  run_from_eq row27758Orientation.signs 32 29 0x80b5b0855084b07470647054b593b07370625081756173617621b980b480218085bab398a895b095b593b083408182718761826185418490b98086407620b39882b76094b9846543706240818761534176218490b4802160762060947354b083b072438170814081803184906194819380434391509195419031 box27758_3_gram14_run0_eq (box27758_3_gram14_run32_eq)

def box27758_3_gram14 : Tree 12 := .close 61 0x80b5b0855084b07470647054b593b07370625081756173617621b980b480218085bab398a895b095b593b083408182718761826185418490b98086407620b39882b76094b9846543706240818761534176218490b4802160762060947354b083b072438170814081803184906194819380434391509195419031
private theorem box27758_3_gram14_checked : box27758_3_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram14_run (by decide +kernel)

def box27758_3_gram12 : Tree 12 := .split 0 0x0 1 9 (145961006837027) box27758_3_gram13 box27758_3_gram14
private theorem box27758_3_gram12_checked : box27758_3_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram12_run box27758_3_gram12_left_eq box27758_3_gram12_right_eq box27758_3_gram13_checked box27758_3_gram14_checked

def box27758_3_gram10 : Tree 12 := .split 12 0x403173814381708187416194609481938043439180919031 4 6 (-136349961869815) box27758_3_gram11 box27758_3_gram12
private theorem box27758_3_gram10_checked : box27758_3_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram10_run box27758_3_gram10_left_eq box27758_3_gram10_right_eq box27758_3_gram11_checked box27758_3_gram12_checked

private def box27758_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram9_right.bind (run row27758Orientation.signs 14 0x5041b398b984b0724081854170418490738040818031819380919031))).map Grid.toRows)
private def box27758_3_gram15_run0 : Option (Grid 12) := box27758_3_gram15_run0Rows.map Grid.ofRows
private theorem box27758_3_gram15_run0_eq : (box27758_3_gram9_right.bind (run row27758Orientation.signs 14 0x5041b398b984b0724081854170418490738040818031819380919031)) = box27758_3_gram15_run0 := by decide +kernel

private theorem box27758_3_gram15_run : box27758_3_gram9_right.bind (run row27758Orientation.signs 14 0x5041b398b984b0724081854170418490738040818031819380919031) = box27758_3_gram15_run0 :=
  box27758_3_gram15_run0_eq

private def box27758_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram15_run0 0 0 4 6 (-136349961869815) false).map Grid.toRows)
private def box27758_3_gram15_left : Option (Grid 12) := box27758_3_gram15_leftRows.map Grid.ofRows
private theorem box27758_3_gram15_left_eq : splitChild? row27758Orientation.signs box27758_3_gram15_run0 0 0 4 6 (-136349961869815) false = box27758_3_gram15_left := by decide +kernel

private def box27758_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram15_run0 0 0 4 6 (-136349961869815) true).map Grid.toRows)
private def box27758_3_gram15_right : Option (Grid 12) := box27758_3_gram15_rightRows.map Grid.ofRows
private theorem box27758_3_gram15_right_eq : splitChild? row27758Orientation.signs box27758_3_gram15_run0 0 0 4 6 (-136349961869815) true = box27758_3_gram15_right := by decide +kernel

private def box27758_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram15_left.bind (run row27758Orientation.signs 32 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085ba6597b2875274617497647164b5324281876153615261326165418231a8217621632121303210b287a1655274617442818271a261826132618741762121303210715432612180754082b77584874082303210706221606120a1657694659461946094))).map Grid.toRows)
private def box27758_3_gram16_run0 : Option (Grid 12) := box27758_3_gram16_run0Rows.map Grid.ofRows
private theorem box27758_3_gram16_run0_eq : (box27758_3_gram15_left.bind (run row27758Orientation.signs 32 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085ba6597b2875274617497647164b5324281876153615261326165418231a8217621632121303210b287a1655274617442818271a261826132618741762121303210715432612180754082b77584874082303210706221606120a1657694659461946094)) = box27758_3_gram16_run0 := by decide +kernel

private def box27758_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram16_run0.bind (run row27758Orientation.signs 32 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085ba6597b2875274617497647164b5324281876153615261326165418231a82176216321))).map Grid.toRows)
private def box27758_3_gram16_run32 : Option (Grid 12) := box27758_3_gram16_run32Rows.map Grid.ofRows
private theorem box27758_3_gram16_run32_eq : (box27758_3_gram16_run0.bind (run row27758Orientation.signs 32 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085ba6597b2875274617497647164b5324281876153615261326165418231a82176216321)) = box27758_3_gram16_run32 := by decide +kernel

private def box27758_3_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram16_run32.bind (run row27758Orientation.signs 3 0x32b7b2855274))).map Grid.toRows)
private def box27758_3_gram16_run64 : Option (Grid 12) := box27758_3_gram16_run64Rows.map Grid.ofRows
private theorem box27758_3_gram16_run64_eq : (box27758_3_gram16_run32.bind (run row27758Orientation.signs 3 0x32b7b2855274)) = box27758_3_gram16_run64 := by decide +kernel

private theorem box27758_3_gram16_run : box27758_3_gram15_left.bind (run row27758Orientation.signs 67 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085ba6597b2875274617497647164b5324281876153615261326165418231a8217621632121303210b287a1655274617442818271a261826132618741762121303210715432612180754082b77584874082303210706221606120a1657694659461946094) = box27758_3_gram16_run64 :=
  run_from_eq row27758Orientation.signs 32 35 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085ba6597b2875274617497647164b5324281876153615261326165418231a8217621632121303210b287a1655274617442818271a261826132618741762121303210715432612180754082b77584874082303210706221606120a1657694659461946094 box27758_3_gram16_run0_eq (run_from_eq row27758Orientation.signs 32 3 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085ba6597b2875274617497647164b5324281876153615261326165418231a82176216321 box27758_3_gram16_run32_eq (box27758_3_gram16_run64_eq))

def box27758_3_gram16 : Tree 12 := .close 67 0x32b7b2855274b352b53242817361536182615261326165418231762163212130321085ba6597b2875274617497647164b5324281876153615261326165418231a8217621632121303210b287a1655274617442818271a261826132618741762121303210715432612180754082b77584874082303210706221606120a1657694659461946094
private theorem box27758_3_gram16_checked : box27758_3_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram16_run (by decide +kernel)

private theorem box27758_3_gram17_run : box27758_3_gram15_right.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram15_right :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram15_right

private def box27758_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram15_right 0 0 1 9 (185497420123172) false).map Grid.toRows)
private def box27758_3_gram17_left : Option (Grid 12) := box27758_3_gram17_leftRows.map Grid.ofRows
private theorem box27758_3_gram17_left_eq : splitChild? row27758Orientation.signs box27758_3_gram15_right 0 0 1 9 (185497420123172) false = box27758_3_gram17_left := by decide +kernel

private def box27758_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram15_right 0 0 1 9 (185497420123172) true).map Grid.toRows)
private def box27758_3_gram17_right : Option (Grid 12) := box27758_3_gram17_rightRows.map Grid.ofRows
private theorem box27758_3_gram17_right_eq : splitChild? row27758Orientation.signs box27758_3_gram15_right 0 0 1 9 (185497420123172) true = box27758_3_gram17_right := by decide +kernel

private def box27758_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram17_left.bind (run row27758Orientation.signs 32 0x21b7b187b1a5b2855284b27452747164b593b193a1824281827187617561a26182617621b980218085bab398a895b984b584b184827187618261854176218490b4808640823021303210b083b0727081408132618741803184902160a165659461946094819395419031))).map Grid.toRows)
private def box27758_3_gram18_run0 : Option (Grid 12) := box27758_3_gram18_run0Rows.map Grid.ofRows
private theorem box27758_3_gram18_run0_eq : (box27758_3_gram17_left.bind (run row27758Orientation.signs 32 0x21b7b187b1a5b2855284b27452747164b593b193a1824281827187617561a26182617621b980218085bab398a895b984b584b184827187618261854176218490b4808640823021303210b083b0727081408132618741803184902160a165659461946094819395419031)) = box27758_3_gram18_run0 := by decide +kernel

private def box27758_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram18_run0.bind (run row27758Orientation.signs 21 0x21b7b187b1a5b2855284b27452747164b593b193a1824281827187617561a26182617621b980218085ba))).map Grid.toRows)
private def box27758_3_gram18_run32 : Option (Grid 12) := box27758_3_gram18_run32Rows.map Grid.ofRows
private theorem box27758_3_gram18_run32_eq : (box27758_3_gram18_run0.bind (run row27758Orientation.signs 21 0x21b7b187b1a5b2855284b27452747164b593b193a1824281827187617561a26182617621b980218085ba)) = box27758_3_gram18_run32 := by decide +kernel

private theorem box27758_3_gram18_run : box27758_3_gram17_left.bind (run row27758Orientation.signs 53 0x21b7b187b1a5b2855284b27452747164b593b193a1824281827187617561a26182617621b980218085bab398a895b984b584b184827187618261854176218490b4808640823021303210b083b0727081408132618741803184902160a165659461946094819395419031) = box27758_3_gram18_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0x21b7b187b1a5b2855284b27452747164b593b193a1824281827187617561a26182617621b980218085bab398a895b984b584b184827187618261854176218490b4808640823021303210b083b0727081408132618741803184902160a165659461946094819395419031 box27758_3_gram18_run0_eq (box27758_3_gram18_run32_eq)

def box27758_3_gram18 : Tree 12 := .close 53 0x21b7b187b1a5b2855284b27452747164b593b193a1824281827187617561a26182617621b980218085bab398a895b984b584b184827187618261854176218490b4808640823021303210b083b0727081408132618741803184902160a165659461946094819395419031
private theorem box27758_3_gram18_checked : box27758_3_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram18_run (by decide +kernel)

private def box27758_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram17_right.bind (run row27758Orientation.signs 26 0x85bab5935341b980b398b984b07270418490b480b08343814081a841854180318490a465a1656594619481938093439195419031))).map Grid.toRows)
private def box27758_3_gram19_run0 : Option (Grid 12) := box27758_3_gram19_run0Rows.map Grid.ofRows
private theorem box27758_3_gram19_run0_eq : (box27758_3_gram17_right.bind (run row27758Orientation.signs 26 0x85bab5935341b980b398b984b07270418490b480b08343814081a841854180318490a465a1656594619481938093439195419031)) = box27758_3_gram19_run0 := by decide +kernel

private theorem box27758_3_gram19_run : box27758_3_gram17_right.bind (run row27758Orientation.signs 26 0x85bab5935341b980b398b984b07270418490b480b08343814081a841854180318490a465a1656594619481938093439195419031) = box27758_3_gram19_run0 :=
  box27758_3_gram19_run0_eq

def box27758_3_gram19 : Tree 12 := .close 26 0x85bab5935341b980b398b984b07270418490b480b08343814081a841854180318490a465a1656594619481938093439195419031
private theorem box27758_3_gram19_checked : box27758_3_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram19_run (by decide +kernel)

def box27758_3_gram17 : Tree 12 := .split 0 0x0 1 9 (185497420123172) box27758_3_gram18 box27758_3_gram19
private theorem box27758_3_gram17_checked : box27758_3_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram17_run box27758_3_gram17_left_eq box27758_3_gram17_right_eq box27758_3_gram18_checked box27758_3_gram19_checked

def box27758_3_gram15 : Tree 12 := .split 14 0x5041b398b984b0724081854170418490738040818031819380919031 4 6 (-136349961869815) box27758_3_gram16 box27758_3_gram17
private theorem box27758_3_gram15_checked : box27758_3_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram15_run box27758_3_gram15_left_eq box27758_3_gram15_right_eq box27758_3_gram16_checked box27758_3_gram17_checked

def box27758_3_gram9 : Tree 12 := .split 0 0x0 1 9 (165729213480100) box27758_3_gram10 box27758_3_gram15
private theorem box27758_3_gram9_checked : box27758_3_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram9_run box27758_3_gram9_left_eq box27758_3_gram9_right_eq box27758_3_gram10_checked box27758_3_gram15_checked

def box27758_3_gram5 : Tree 12 := .split 0 0x0 4 6 (-159321850168625) box27758_3_gram6 box27758_3_gram9
private theorem box27758_3_gram5_checked : box27758_3_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram5_run box27758_3_gram5_left_eq box27758_3_gram5_right_eq box27758_3_gram6_checked box27758_3_gram9_checked

def box27758_3_gram1 : Tree 12 := .split 0 0x0 1 9 (126192800193955) box27758_3_gram2 box27758_3_gram5
theorem box27758_3_gram1_checked : box27758_3_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram1_run box27758_3_gram1_left_eq box27758_3_gram1_right_eq box27758_3_gram2_checked box27758_3_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
