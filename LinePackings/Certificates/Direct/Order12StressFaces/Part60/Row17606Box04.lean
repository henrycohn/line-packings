module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17606_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box17606_4_start : Option (Grid 12) := box17606_4_startRows.map Grid.ofRows
private theorem box17606_4_start_eq : (some (angleStart row17606Pattern row17606Cuts (205265626766245, 205635062673177))) = box17606_4_start := by decide +kernel

private def box17606_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_start.bind (run row17606Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box17606_4_gram0_run0 : Option (Grid 12) := box17606_4_gram0_run0Rows.map Grid.ofRows
private theorem box17606_4_gram0_run0_eq : (box17606_4_start.bind (run row17606Orientation.signs 4 0x2130321021303210)) = box17606_4_gram0_run0 := by decide +kernel

private theorem box17606_4_gram0_run : box17606_4_start.bind (run row17606Orientation.signs 4 0x2130321021303210) = box17606_4_gram0_run0 :=
  box17606_4_gram0_run0_eq

private def box17606_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram0_run0 0 0 0 5 (114066519206825) false).map Grid.toRows)
private def box17606_4_gram0_left : Option (Grid 12) := box17606_4_gram0_leftRows.map Grid.ofRows
private theorem box17606_4_gram0_left_eq : splitChild? row17606Orientation.signs box17606_4_gram0_run0 0 0 0 5 (114066519206825) false = box17606_4_gram0_left := by decide +kernel

private def box17606_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram0_run0 0 0 0 5 (114066519206825) true).map Grid.toRows)
private def box17606_4_gram0_right : Option (Grid 12) := box17606_4_gram0_rightRows.map Grid.ofRows
private theorem box17606_4_gram0_right_eq : splitChild? row17606Orientation.signs box17606_4_gram0_run0 0 0 0 5 (114066519206825) true = box17606_4_gram0_right := by decide +kernel

private theorem box17606_4_gram1_run : box17606_4_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_4_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_4_gram0_left

private def box17606_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram0_left 0 0 1 5 (114066519206825) false).map Grid.toRows)
private def box17606_4_gram1_left : Option (Grid 12) := box17606_4_gram1_leftRows.map Grid.ofRows
private theorem box17606_4_gram1_left_eq : splitChild? row17606Orientation.signs box17606_4_gram0_left 0 0 1 5 (114066519206825) false = box17606_4_gram1_left := by decide +kernel

private def box17606_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram0_left 0 0 1 5 (114066519206825) true).map Grid.toRows)
private def box17606_4_gram1_right : Option (Grid 12) := box17606_4_gram1_rightRows.map Grid.ofRows
private theorem box17606_4_gram1_right_eq : splitChild? row17606Orientation.signs box17606_4_gram0_left 0 0 1 5 (114066519206825) true = box17606_4_gram1_right := by decide +kernel

private theorem box17606_4_gram2_run : box17606_4_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_4_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_4_gram1_left

private def box17606_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram1_left 0 0 0 5 (68282247473649) false).map Grid.toRows)
private def box17606_4_gram2_left : Option (Grid 12) := box17606_4_gram2_leftRows.map Grid.ofRows
private theorem box17606_4_gram2_left_eq : splitChild? row17606Orientation.signs box17606_4_gram1_left 0 0 0 5 (68282247473649) false = box17606_4_gram2_left := by decide +kernel

private def box17606_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram1_left 0 0 0 5 (68282247473649) true).map Grid.toRows)
private def box17606_4_gram2_right : Option (Grid 12) := box17606_4_gram2_rightRows.map Grid.ofRows
private theorem box17606_4_gram2_right_eq : splitChild? row17606Orientation.signs box17606_4_gram1_left 0 0 0 5 (68282247473649) true = box17606_4_gram2_right := by decide +kernel

private def box17606_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram2_left.bind (run row17606Orientation.signs 16 0x906560725072765270527590957095607650509797a570a5a095a05270529560))).map Grid.toRows)
private def box17606_4_gram3_run0 : Option (Grid 12) := box17606_4_gram3_run0Rows.map Grid.ofRows
private theorem box17606_4_gram3_run0_eq : (box17606_4_gram2_left.bind (run row17606Orientation.signs 16 0x906560725072765270527590957095607650509797a570a5a095a05270529560)) = box17606_4_gram3_run0 := by decide +kernel

private theorem box17606_4_gram3_run : box17606_4_gram2_left.bind (run row17606Orientation.signs 16 0x906560725072765270527590957095607650509797a570a5a095a05270529560) = box17606_4_gram3_run0 :=
  box17606_4_gram3_run0_eq

def box17606_4_gram3 : Tree 12 := .close 16 0x906560725072765270527590957095607650509797a570a5a095a05270529560
private theorem box17606_4_gram3_checked : box17606_4_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_4_gram3_run (by decide +kernel)

private def box17606_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram2_right.bind (run row17606Orientation.signs 13 0xb781b75175907150509797a57095759097a59560956292606052))).map Grid.toRows)
private def box17606_4_gram4_run0 : Option (Grid 12) := box17606_4_gram4_run0Rows.map Grid.ofRows
private theorem box17606_4_gram4_run0_eq : (box17606_4_gram2_right.bind (run row17606Orientation.signs 13 0xb781b75175907150509797a57095759097a59560956292606052)) = box17606_4_gram4_run0 := by decide +kernel

private theorem box17606_4_gram4_run : box17606_4_gram2_right.bind (run row17606Orientation.signs 13 0xb781b75175907150509797a57095759097a59560956292606052) = box17606_4_gram4_run0 :=
  box17606_4_gram4_run0_eq

def box17606_4_gram4 : Tree 12 := .close 13 0xb781b75175907150509797a57095759097a59560956292606052
private theorem box17606_4_gram4_checked : box17606_4_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box17606_4_gram4_run (by decide +kernel)

def box17606_4_gram2 : Tree 12 := .split 0 0x0 0 5 (68282247473649) box17606_4_gram3 box17606_4_gram4
private theorem box17606_4_gram2_checked : box17606_4_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_4_gram2_run box17606_4_gram2_left_eq box17606_4_gram2_right_eq box17606_4_gram3_checked box17606_4_gram4_checked

private def box17606_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram1_right.bind (run row17606Orientation.signs 32 0xb054b083807282b1709597a5a041b32195609540b15440515021946021303210405121505120502121303210215021303210502121502130512032105021213051203210213032102150))).map Grid.toRows)
private def box17606_4_gram5_run0 : Option (Grid 12) := box17606_4_gram5_run0Rows.map Grid.ofRows
private theorem box17606_4_gram5_run0_eq : (box17606_4_gram1_right.bind (run row17606Orientation.signs 32 0xb054b083807282b1709597a5a041b32195609540b15440515021946021303210405121505120502121303210215021303210502121502130512032105021213051203210213032102150)) = box17606_4_gram5_run0 := by decide +kernel

private def box17606_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram5_run0.bind (run row17606Orientation.signs 5 0xb054b083807282b17095))).map Grid.toRows)
private def box17606_4_gram5_run32 : Option (Grid 12) := box17606_4_gram5_run32Rows.map Grid.ofRows
private theorem box17606_4_gram5_run32_eq : (box17606_4_gram5_run0.bind (run row17606Orientation.signs 5 0xb054b083807282b17095)) = box17606_4_gram5_run32 := by decide +kernel

private theorem box17606_4_gram5_run : box17606_4_gram1_right.bind (run row17606Orientation.signs 37 0xb054b083807282b1709597a5a041b32195609540b15440515021946021303210405121505120502121303210215021303210502121502130512032105021213051203210213032102150) = box17606_4_gram5_run32 :=
  run_from_eq row17606Orientation.signs 32 5 0xb054b083807282b1709597a5a041b32195609540b15440515021946021303210405121505120502121303210215021303210502121502130512032105021213051203210213032102150 box17606_4_gram5_run0_eq (box17606_4_gram5_run32_eq)

private def box17606_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram5_run32 0 0 0 5 (76786541832871) false).map Grid.toRows)
private def box17606_4_gram5_left : Option (Grid 12) := box17606_4_gram5_leftRows.map Grid.ofRows
private theorem box17606_4_gram5_left_eq : splitChild? row17606Orientation.signs box17606_4_gram5_run32 0 0 0 5 (76786541832871) false = box17606_4_gram5_left := by decide +kernel

private def box17606_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram5_run32 0 0 0 5 (76786541832871) true).map Grid.toRows)
private def box17606_4_gram5_right : Option (Grid 12) := box17606_4_gram5_rightRows.map Grid.ofRows
private theorem box17606_4_gram5_right_eq : splitChild? row17606Orientation.signs box17606_4_gram5_run32 0 0 0 5 (76786541832871) true = box17606_4_gram5_right := by decide +kernel

private def box17606_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram5_left.bind (run row17606Orientation.signs 3 0xb541b1505120))).map Grid.toRows)
private def box17606_4_gram6_run0 : Option (Grid 12) := box17606_4_gram6_run0Rows.map Grid.ofRows
private theorem box17606_4_gram6_run0_eq : (box17606_4_gram5_left.bind (run row17606Orientation.signs 3 0xb541b1505120)) = box17606_4_gram6_run0 := by decide +kernel

private theorem box17606_4_gram6_run : box17606_4_gram5_left.bind (run row17606Orientation.signs 3 0xb541b1505120) = box17606_4_gram6_run0 :=
  box17606_4_gram6_run0_eq

def box17606_4_gram6 : Tree 12 := .close 3 0xb541b1505120
private theorem box17606_4_gram6_checked : box17606_4_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box17606_4_gram6_run (by decide +kernel)

private def box17606_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram5_right.bind (run row17606Orientation.signs 16 0xa820a287a087a895a095a875985385b182b18521827095602150813051205310))).map Grid.toRows)
private def box17606_4_gram7_run0 : Option (Grid 12) := box17606_4_gram7_run0Rows.map Grid.ofRows
private theorem box17606_4_gram7_run0_eq : (box17606_4_gram5_right.bind (run row17606Orientation.signs 16 0xa820a287a087a895a095a875985385b182b18521827095602150813051205310)) = box17606_4_gram7_run0 := by decide +kernel

private theorem box17606_4_gram7_run : box17606_4_gram5_right.bind (run row17606Orientation.signs 16 0xa820a287a087a895a095a875985385b182b18521827095602150813051205310) = box17606_4_gram7_run0 :=
  box17606_4_gram7_run0_eq

def box17606_4_gram7 : Tree 12 := .close 16 0xa820a287a087a895a095a875985385b182b18521827095602150813051205310
private theorem box17606_4_gram7_checked : box17606_4_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box17606_4_gram7_run (by decide +kernel)

def box17606_4_gram5 : Tree 12 := .split 37 0xb054b083807282b1709597a5a041b32195609540b15440515021946021303210405121505120502121303210215021303210502121502130512032105021213051203210213032102150 0 5 (76786541832871) box17606_4_gram6 box17606_4_gram7
private theorem box17606_4_gram5_checked : box17606_4_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_4_gram5_run box17606_4_gram5_left_eq box17606_4_gram5_right_eq box17606_4_gram6_checked box17606_4_gram7_checked

def box17606_4_gram1 : Tree 12 := .split 0 0x0 1 5 (114066519206825) box17606_4_gram2 box17606_4_gram5
private theorem box17606_4_gram1_checked : box17606_4_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_4_gram1_run box17606_4_gram1_left_eq box17606_4_gram1_right_eq box17606_4_gram2_checked box17606_4_gram5_checked

private theorem box17606_4_gram8_run : box17606_4_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_4_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_4_gram0_right

private def box17606_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram0_right 0 0 1 5 (114066519206825) false).map Grid.toRows)
private def box17606_4_gram8_left : Option (Grid 12) := box17606_4_gram8_leftRows.map Grid.ofRows
private theorem box17606_4_gram8_left_eq : splitChild? row17606Orientation.signs box17606_4_gram0_right 0 0 1 5 (114066519206825) false = box17606_4_gram8_left := by decide +kernel

private def box17606_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram0_right 0 0 1 5 (114066519206825) true).map Grid.toRows)
private def box17606_4_gram8_right : Option (Grid 12) := box17606_4_gram8_rightRows.map Grid.ofRows
private theorem box17606_4_gram8_right_eq : splitChild? row17606Orientation.signs box17606_4_gram0_right 0 0 1 5 (114066519206825) true = box17606_4_gram8_right := by decide +kernel

private def box17606_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram8_left.bind (run row17606Orientation.signs 5 0x40314310403143104051))).map Grid.toRows)
private def box17606_4_gram9_run0 : Option (Grid 12) := box17606_4_gram9_run0Rows.map Grid.ofRows
private theorem box17606_4_gram9_run0_eq : (box17606_4_gram8_left.bind (run row17606Orientation.signs 5 0x40314310403143104051)) = box17606_4_gram9_run0 := by decide +kernel

private theorem box17606_4_gram9_run : box17606_4_gram8_left.bind (run row17606Orientation.signs 5 0x40314310403143104051) = box17606_4_gram9_run0 :=
  box17606_4_gram9_run0_eq

private def box17606_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram9_run0 0 0 1 5 (68282247473649) false).map Grid.toRows)
private def box17606_4_gram9_left : Option (Grid 12) := box17606_4_gram9_leftRows.map Grid.ofRows
private theorem box17606_4_gram9_left_eq : splitChild? row17606Orientation.signs box17606_4_gram9_run0 0 0 1 5 (68282247473649) false = box17606_4_gram9_left := by decide +kernel

private def box17606_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram9_run0 0 0 1 5 (68282247473649) true).map Grid.toRows)
private def box17606_4_gram9_right : Option (Grid 12) := box17606_4_gram9_rightRows.map Grid.ofRows
private theorem box17606_4_gram9_right_eq : splitChild? row17606Orientation.signs box17606_4_gram9_run0 0 0 1 5 (68282247473649) true = box17606_4_gram9_right := by decide +kernel

private def box17606_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram9_left.bind (run row17606Orientation.signs 11 0x541051a771a5a1857185a875715485b1504140314310))).map Grid.toRows)
private def box17606_4_gram10_run0 : Option (Grid 12) := box17606_4_gram10_run0Rows.map Grid.ofRows
private theorem box17606_4_gram10_run0_eq : (box17606_4_gram9_left.bind (run row17606Orientation.signs 11 0x541051a771a5a1857185a875715485b1504140314310)) = box17606_4_gram10_run0 := by decide +kernel

private theorem box17606_4_gram10_run : box17606_4_gram9_left.bind (run row17606Orientation.signs 11 0x541051a771a5a1857185a875715485b1504140314310) = box17606_4_gram10_run0 :=
  box17606_4_gram10_run0_eq

def box17606_4_gram10 : Tree 12 := .close 11 0x541051a771a5a1857185a875715485b1504140314310
private theorem box17606_4_gram10_checked : box17606_4_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box17606_4_gram10_run (by decide +kernel)

private def box17606_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram9_right.bind (run row17606Orientation.signs 20 0x81a771a5a1857185a87585b1a581a85181a5a87585b1852121507120b15482b15041403121504310))).map Grid.toRows)
private def box17606_4_gram11_run0 : Option (Grid 12) := box17606_4_gram11_run0Rows.map Grid.ofRows
private theorem box17606_4_gram11_run0_eq : (box17606_4_gram9_right.bind (run row17606Orientation.signs 20 0x81a771a5a1857185a87585b1a581a85181a5a87585b1852121507120b15482b15041403121504310)) = box17606_4_gram11_run0 := by decide +kernel

private theorem box17606_4_gram11_run : box17606_4_gram9_right.bind (run row17606Orientation.signs 20 0x81a771a5a1857185a87585b1a581a85181a5a87585b1852121507120b15482b15041403121504310) = box17606_4_gram11_run0 :=
  box17606_4_gram11_run0_eq

def box17606_4_gram11 : Tree 12 := .close 20 0x81a771a5a1857185a87585b1a581a85181a5a87585b1852121507120b15482b15041403121504310
private theorem box17606_4_gram11_checked : box17606_4_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box17606_4_gram11_run (by decide +kernel)

def box17606_4_gram9 : Tree 12 := .split 5 0x40314310403143104051 1 5 (68282247473649) box17606_4_gram10 box17606_4_gram11
private theorem box17606_4_gram9_checked : box17606_4_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box17606_4_gram9_run box17606_4_gram9_left_eq box17606_4_gram9_right_eq box17606_4_gram10_checked box17606_4_gram11_checked

private theorem box17606_4_gram12_run : box17606_4_gram8_right.bind (run row17606Orientation.signs 0 0x0) = box17606_4_gram8_right :=
  run_from_zero row17606Orientation.signs 0 box17606_4_gram8_right

private def box17606_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram8_right 0 0 0 5 (159850790940001) false).map Grid.toRows)
private def box17606_4_gram12_left : Option (Grid 12) := box17606_4_gram12_leftRows.map Grid.ofRows
private theorem box17606_4_gram12_left_eq : splitChild? row17606Orientation.signs box17606_4_gram8_right 0 0 0 5 (159850790940001) false = box17606_4_gram12_left := by decide +kernel

private def box17606_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram8_right 0 0 0 5 (159850790940001) true).map Grid.toRows)
private def box17606_4_gram12_right : Option (Grid 12) := box17606_4_gram12_rightRows.map Grid.ofRows
private theorem box17606_4_gram12_right_eq : splitChild? row17606Orientation.signs box17606_4_gram8_right 0 0 0 5 (159850790940001) true = box17606_4_gram12_right := by decide +kernel

private def box17606_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram12_left.bind (run row17606Orientation.signs 3 0x956292606052))).map Grid.toRows)
private def box17606_4_gram13_run0 : Option (Grid 12) := box17606_4_gram13_run0Rows.map Grid.ofRows
private theorem box17606_4_gram13_run0_eq : (box17606_4_gram12_left.bind (run row17606Orientation.signs 3 0x956292606052)) = box17606_4_gram13_run0 := by decide +kernel

private theorem box17606_4_gram13_run : box17606_4_gram12_left.bind (run row17606Orientation.signs 3 0x956292606052) = box17606_4_gram13_run0 :=
  box17606_4_gram13_run0_eq

private def box17606_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram13_run0 0 0 1 5 (159850790940001) false).map Grid.toRows)
private def box17606_4_gram13_left : Option (Grid 12) := box17606_4_gram13_leftRows.map Grid.ofRows
private theorem box17606_4_gram13_left_eq : splitChild? row17606Orientation.signs box17606_4_gram13_run0 0 0 1 5 (159850790940001) false = box17606_4_gram13_left := by decide +kernel

private def box17606_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram13_run0 0 0 1 5 (159850790940001) true).map Grid.toRows)
private def box17606_4_gram13_right : Option (Grid 12) := box17606_4_gram13_rightRows.map Grid.ofRows
private theorem box17606_4_gram13_right_eq : splitChild? row17606Orientation.signs box17606_4_gram13_run0 0 0 1 5 (159850790940001) true = box17606_4_gram13_right := by decide +kernel

private def box17606_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram13_left.bind (run row17606Orientation.signs 2 0x82b1b154))).map Grid.toRows)
private def box17606_4_gram14_run0 : Option (Grid 12) := box17606_4_gram14_run0Rows.map Grid.ofRows
private theorem box17606_4_gram14_run0_eq : (box17606_4_gram13_left.bind (run row17606Orientation.signs 2 0x82b1b154)) = box17606_4_gram14_run0 := by decide +kernel

private theorem box17606_4_gram14_run : box17606_4_gram13_left.bind (run row17606Orientation.signs 2 0x82b1b154) = box17606_4_gram14_run0 :=
  box17606_4_gram14_run0_eq

private def box17606_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram14_run0 0 0 0 5 (136958655073413) false).map Grid.toRows)
private def box17606_4_gram14_left : Option (Grid 12) := box17606_4_gram14_leftRows.map Grid.ofRows
private theorem box17606_4_gram14_left_eq : splitChild? row17606Orientation.signs box17606_4_gram14_run0 0 0 0 5 (136958655073413) false = box17606_4_gram14_left := by decide +kernel

private def box17606_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram14_run0 0 0 0 5 (136958655073413) true).map Grid.toRows)
private def box17606_4_gram14_right : Option (Grid 12) := box17606_4_gram14_rightRows.map Grid.ofRows
private theorem box17606_4_gram14_right_eq : splitChild? row17606Orientation.signs box17606_4_gram14_run0 0 0 0 5 (136958655073413) true = box17606_4_gram14_right := by decide +kernel

private def box17606_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram14_left.bind (run row17606Orientation.signs 8 0x3120328773a5a39582b1956021505310))).map Grid.toRows)
private def box17606_4_gram15_run0 : Option (Grid 12) := box17606_4_gram15_run0Rows.map Grid.ofRows
private theorem box17606_4_gram15_run0_eq : (box17606_4_gram14_left.bind (run row17606Orientation.signs 8 0x3120328773a5a39582b1956021505310)) = box17606_4_gram15_run0 := by decide +kernel

private theorem box17606_4_gram15_run : box17606_4_gram14_left.bind (run row17606Orientation.signs 8 0x3120328773a5a39582b1956021505310) = box17606_4_gram15_run0 :=
  box17606_4_gram15_run0_eq

def box17606_4_gram15 : Tree 12 := .close 8 0x3120328773a5a39582b1956021505310
private theorem box17606_4_gram15_checked : box17606_4_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box17606_4_gram15_run (by decide +kernel)

private def box17606_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram14_right.bind (run row17606Orientation.signs 32 0x862182a086908290a250213098a792a7a897a2873287a08797a573a5a895a3958295a0958095709586936193985397539560631091a49562a041403194609260615032107385a185a87561526052405285b182b1852121505310))).map Grid.toRows)
private def box17606_4_gram16_run0 : Option (Grid 12) := box17606_4_gram16_run0Rows.map Grid.ofRows
private theorem box17606_4_gram16_run0_eq : (box17606_4_gram14_right.bind (run row17606Orientation.signs 32 0x862182a086908290a250213098a792a7a897a2873287a08797a573a5a895a3958295a0958095709586936193985397539560631091a49562a041403194609260615032107385a185a87561526052405285b182b1852121505310)) = box17606_4_gram16_run0 := by decide +kernel

private def box17606_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram16_run0.bind (run row17606Orientation.signs 13 0x862182a086908290a250213098a792a7a897a2873287a08797a5))).map Grid.toRows)
private def box17606_4_gram16_run32 : Option (Grid 12) := box17606_4_gram16_run32Rows.map Grid.ofRows
private theorem box17606_4_gram16_run32_eq : (box17606_4_gram16_run0.bind (run row17606Orientation.signs 13 0x862182a086908290a250213098a792a7a897a2873287a08797a5)) = box17606_4_gram16_run32 := by decide +kernel

private theorem box17606_4_gram16_run : box17606_4_gram14_right.bind (run row17606Orientation.signs 45 0x862182a086908290a250213098a792a7a897a2873287a08797a573a5a895a3958295a0958095709586936193985397539560631091a49562a041403194609260615032107385a185a87561526052405285b182b1852121505310) = box17606_4_gram16_run32 :=
  run_from_eq row17606Orientation.signs 32 13 0x862182a086908290a250213098a792a7a897a2873287a08797a573a5a895a3958295a0958095709586936193985397539560631091a49562a041403194609260615032107385a185a87561526052405285b182b1852121505310 box17606_4_gram16_run0_eq (box17606_4_gram16_run32_eq)

def box17606_4_gram16 : Tree 12 := .close 45 0x862182a086908290a250213098a792a7a897a2873287a08797a573a5a895a3958295a0958095709586936193985397539560631091a49562a041403194609260615032107385a185a87561526052405285b182b1852121505310
private theorem box17606_4_gram16_checked : box17606_4_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box17606_4_gram16_run (by decide +kernel)

def box17606_4_gram14 : Tree 12 := .split 2 0x82b1b154 0 5 (136958655073413) box17606_4_gram15 box17606_4_gram16
private theorem box17606_4_gram14_checked : box17606_4_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box17606_4_gram14_run box17606_4_gram14_left_eq box17606_4_gram14_right_eq box17606_4_gram15_checked box17606_4_gram16_checked

private def box17606_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram13_right.bind (run row17606Orientation.signs 32 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b85396b79521b4b354b983b08342536152b342634240614321b96021303210539621b4b354b08342536152b942b642b3426342b042803282b1432121303210539621b4b354425363424321925021305320321097a592652154425343219560213053203210215442539543432194604250213043103210b1542154b05440515310))).map Grid.toRows)
private def box17606_4_gram17_run0 : Option (Grid 12) := box17606_4_gram17_run0Rows.map Grid.ofRows
private theorem box17606_4_gram17_run0_eq : (box17606_4_gram13_right.bind (run row17606Orientation.signs 32 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b85396b79521b4b354b983b08342536152b342634240614321b96021303210539621b4b354b08342536152b942b642b3426342b042803282b1432121303210539621b4b354425363424321925021305320321097a592652154425343219560213053203210215442539543432194604250213043103210b1542154b05440515310)) = box17606_4_gram17_run0 := by decide +kernel

private def box17606_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram17_run0.bind (run row17606Orientation.signs 32 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b85396b79521b4b354b983b08342536152b342634240614321b96021303210539621b4b354b08342536152b942b642b3426342b042803282b14321213032105396))).map Grid.toRows)
private def box17606_4_gram17_run32 : Option (Grid 12) := box17606_4_gram17_run32Rows.map Grid.ofRows
private theorem box17606_4_gram17_run32_eq : (box17606_4_gram17_run0.bind (run row17606Orientation.signs 32 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b85396b79521b4b354b983b08342536152b342634240614321b96021303210539621b4b354b08342536152b942b642b3426342b042803282b14321213032105396)) = box17606_4_gram17_run32 := by decide +kernel

private def box17606_4_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram17_run32.bind (run row17606Orientation.signs 32 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b8))).map Grid.toRows)
private def box17606_4_gram17_run64 : Option (Grid 12) := box17606_4_gram17_run64Rows.map Grid.ofRows
private theorem box17606_4_gram17_run64_eq : (box17606_4_gram17_run32.bind (run row17606Orientation.signs 32 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b8)) = box17606_4_gram17_run64 := by decide +kernel

private def box17606_4_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram17_run64.bind (run row17606Orientation.signs 19 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a375))).map Grid.toRows)
private def box17606_4_gram17_run96 : Option (Grid 12) := box17606_4_gram17_run96Rows.map Grid.ofRows
private theorem box17606_4_gram17_run96_eq : (box17606_4_gram17_run64.bind (run row17606Orientation.signs 19 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a375)) = box17606_4_gram17_run96 := by decide +kernel

private theorem box17606_4_gram17_run : box17606_4_gram13_right.bind (run row17606Orientation.signs 115 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b85396b79521b4b354b983b08342536152b342634240614321b96021303210539621b4b354b08342536152b942b642b3426342b042803282b1432121303210539621b4b354425363424321925021305320321097a592652154425343219560213053203210215442539543432194604250213043103210b1542154b05440515310) = box17606_4_gram17_run96 :=
  run_from_eq row17606Orientation.signs 32 83 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b85396b79521b4b354b983b08342536152b342634240614321b96021303210539621b4b354b08342536152b942b642b3426342b042803282b1432121303210539621b4b354425363424321925021305320321097a592652154425343219560213053203210215442539543432194604250213043103210b1542154b05440515310 box17606_4_gram17_run0_eq (run_from_eq row17606Orientation.signs 32 51 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b85396b79521b4b354b983b08342536152b342634240614321b96021303210539621b4b354b08342536152b942b642b3426342b042803282b14321213032105396 box17606_4_gram17_run32_eq (run_from_eq row17606Orientation.signs 32 19 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b8 box17606_4_gram17_run64_eq (box17606_4_gram17_run96_eq)))

def box17606_4_gram17 : Tree 12 := .close 115 0x3287739597a497537532743282b1423143219460321074a943a973b894a7539697a5b795a3759753b3426342753274324061b96094602130321074a973b8539697a5b79521b4b354b0839753945342536152b3426342753240614321b96094602130321073b85396b79521b4b354b983b08342536152b342634240614321b96021303210539621b4b354b08342536152b942b642b3426342b042803282b1432121303210539621b4b354425363424321925021305320321097a592652154425343219560213053203210215442539543432194604250213043103210b1542154b05440515310
private theorem box17606_4_gram17_checked : box17606_4_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box17606_4_gram17_run (by decide +kernel)

def box17606_4_gram13 : Tree 12 := .split 3 0x956292606052 1 5 (159850790940001) box17606_4_gram14 box17606_4_gram17
private theorem box17606_4_gram13_checked : box17606_4_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box17606_4_gram13_run box17606_4_gram13_left_eq box17606_4_gram13_right_eq box17606_4_gram14_checked box17606_4_gram17_checked

private def box17606_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram12_right.bind (run row17606Orientation.signs 12 0x403132404310425040524031425043104031431060524052))).map Grid.toRows)
private def box17606_4_gram18_run0 : Option (Grid 12) := box17606_4_gram18_run0Rows.map Grid.ofRows
private theorem box17606_4_gram18_run0_eq : (box17606_4_gram12_right.bind (run row17606Orientation.signs 12 0x403132404310425040524031425043104031431060524052)) = box17606_4_gram18_run0 := by decide +kernel

private theorem box17606_4_gram18_run : box17606_4_gram12_right.bind (run row17606Orientation.signs 12 0x403132404310425040524031425043104031431060524052) = box17606_4_gram18_run0 :=
  box17606_4_gram18_run0_eq

private def box17606_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram18_run0 0 0 1 5 (159850790940001) false).map Grid.toRows)
private def box17606_4_gram18_left : Option (Grid 12) := box17606_4_gram18_leftRows.map Grid.ofRows
private theorem box17606_4_gram18_left_eq : splitChild? row17606Orientation.signs box17606_4_gram18_run0 0 0 1 5 (159850790940001) false = box17606_4_gram18_left := by decide +kernel

private def box17606_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram18_run0 0 0 1 5 (159850790940001) true).map Grid.toRows)
private def box17606_4_gram18_right : Option (Grid 12) := box17606_4_gram18_rightRows.map Grid.ofRows
private theorem box17606_4_gram18_right_eq : splitChild? row17606Orientation.signs box17606_4_gram18_run0 0 0 1 5 (159850790940001) true = box17606_4_gram18_right := by decide +kernel

private def box17606_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram18_left.bind (run row17606Orientation.signs 32 0x4253405240313240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b32132404310425340524031324043104253403132404310405284b5425385b140313240431042534052853282b1403132404310b1544253405240312150324053104310))).map Grid.toRows)
private def box17606_4_gram19_run0 : Option (Grid 12) := box17606_4_gram19_run0Rows.map Grid.ofRows
private theorem box17606_4_gram19_run0_eq : (box17606_4_gram18_left.bind (run row17606Orientation.signs 32 0x4253405240313240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b32132404310425340524031324043104253403132404310405284b5425385b140313240431042534052853282b1403132404310b1544253405240312150324053104310)) = box17606_4_gram19_run0 := by decide +kernel

private def box17606_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram19_run0.bind (run row17606Orientation.signs 32 0x4253405240313240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b3213240))).map Grid.toRows)
private def box17606_4_gram19_run32 : Option (Grid 12) := box17606_4_gram19_run32Rows.map Grid.ofRows
private theorem box17606_4_gram19_run32_eq : (box17606_4_gram19_run0.bind (run row17606Orientation.signs 32 0x4253405240313240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b3213240)) = box17606_4_gram19_run32 := by decide +kernel

private theorem box17606_4_gram19_run : box17606_4_gram18_left.bind (run row17606Orientation.signs 64 0x4253405240313240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b32132404310425340524031324043104253403132404310405284b5425385b140313240431042534052853282b1403132404310b1544253405240312150324053104310) = box17606_4_gram19_run32 :=
  run_from_eq row17606Orientation.signs 32 32 0x4253405240313240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b32132404310425340524031324043104253403132404310405284b5425385b140313240431042534052853282b1403132404310b1544253405240312150324053104310 box17606_4_gram19_run0_eq (box17606_4_gram19_run32_eq)

private def box17606_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram19_run32 0 0 0 5 (182742926806589) false).map Grid.toRows)
private def box17606_4_gram19_left : Option (Grid 12) := box17606_4_gram19_leftRows.map Grid.ofRows
private theorem box17606_4_gram19_left_eq : splitChild? row17606Orientation.signs box17606_4_gram19_run32 0 0 0 5 (182742926806589) false = box17606_4_gram19_left := by decide +kernel

private def box17606_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_4_gram19_run32 0 0 0 5 (182742926806589) true).map Grid.toRows)
private def box17606_4_gram19_right : Option (Grid 12) := box17606_4_gram19_rightRows.map Grid.ofRows
private theorem box17606_4_gram19_right_eq : splitChild? row17606Orientation.signs box17606_4_gram19_run32 0 0 0 5 (182742926806589) true = box17606_4_gram19_right := by decide +kernel

private def box17606_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram19_left.bind (run row17606Orientation.signs 32 0x204142314031432132404230213043a9328773a5a395a37594538253425340527532403143219560946032407385425395436052405282b14031432194604250215032405310))).map Grid.toRows)
private def box17606_4_gram20_run0 : Option (Grid 12) := box17606_4_gram20_run0Rows.map Grid.ofRows
private theorem box17606_4_gram20_run0_eq : (box17606_4_gram19_left.bind (run row17606Orientation.signs 32 0x204142314031432132404230213043a9328773a5a395a37594538253425340527532403143219560946032407385425395436052405282b14031432194604250215032405310)) = box17606_4_gram20_run0 := by decide +kernel

private def box17606_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram20_run0.bind (run row17606Orientation.signs 3 0x204142314031))).map Grid.toRows)
private def box17606_4_gram20_run32 : Option (Grid 12) := box17606_4_gram20_run32Rows.map Grid.ofRows
private theorem box17606_4_gram20_run32_eq : (box17606_4_gram20_run0.bind (run row17606Orientation.signs 3 0x204142314031)) = box17606_4_gram20_run32 := by decide +kernel

private theorem box17606_4_gram20_run : box17606_4_gram19_left.bind (run row17606Orientation.signs 35 0x204142314031432132404230213043a9328773a5a395a37594538253425340527532403143219560946032407385425395436052405282b14031432194604250215032405310) = box17606_4_gram20_run32 :=
  run_from_eq row17606Orientation.signs 32 3 0x204142314031432132404230213043a9328773a5a395a37594538253425340527532403143219560946032407385425395436052405282b14031432194604250215032405310 box17606_4_gram20_run0_eq (box17606_4_gram20_run32_eq)

def box17606_4_gram20 : Tree 12 := .close 35 0x204142314031432132404230213043a9328773a5a395a37594538253425340527532403143219560946032407385425395436052405282b14031432194604250215032405310
private theorem box17606_4_gram20_checked : box17606_4_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box17606_4_gram20_run (by decide +kernel)

private def box17606_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram19_right.bind (run row17606Orientation.signs 19 0x43a9a385a87585b484537532432121b094604260324053b87385b05460524052b32121505310))).map Grid.toRows)
private def box17606_4_gram21_run0 : Option (Grid 12) := box17606_4_gram21_run0Rows.map Grid.ofRows
private theorem box17606_4_gram21_run0_eq : (box17606_4_gram19_right.bind (run row17606Orientation.signs 19 0x43a9a385a87585b484537532432121b094604260324053b87385b05460524052b32121505310)) = box17606_4_gram21_run0 := by decide +kernel

private theorem box17606_4_gram21_run : box17606_4_gram19_right.bind (run row17606Orientation.signs 19 0x43a9a385a87585b484537532432121b094604260324053b87385b05460524052b32121505310) = box17606_4_gram21_run0 :=
  box17606_4_gram21_run0_eq

def box17606_4_gram21 : Tree 12 := .close 19 0x43a9a385a87585b484537532432121b094604260324053b87385b05460524052b32121505310
private theorem box17606_4_gram21_checked : box17606_4_gram21.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box17606_4_gram21_run (by decide +kernel)

def box17606_4_gram19 : Tree 12 := .split 64 0x4253405240313240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b3213240431053b8425340524031b32132404310425340524031324043104253403132404310405284b5425385b140313240431042534052853282b1403132404310b1544253405240312150324053104310 0 5 (182742926806589) box17606_4_gram20 box17606_4_gram21
private theorem box17606_4_gram19_checked : box17606_4_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box17606_4_gram19_run box17606_4_gram19_left_eq box17606_4_gram19_right_eq box17606_4_gram20_checked box17606_4_gram21_checked

private def box17606_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram18_right.bind (run row17606Orientation.signs 32 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321946021303210539684b5926585b421b482534253914373829562406261526342604284214321946021303210539684b5926521b4825342536342853282b192314031432121303210539621b4b3544253954391436342432194602130321053b82154b0544253b3214321213032105396b1542154425363403240213053104310))).map Grid.toRows)
private def box17606_4_gram22_run0 : Option (Grid 12) := box17606_4_gram22_run0Rows.map Grid.ofRows
private theorem box17606_4_gram22_run0_eq : (box17606_4_gram18_right.bind (run row17606Orientation.signs 32 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321946021303210539684b5926585b421b482534253914373829562406261526342604284214321946021303210539684b5926521b4825342536342853282b192314031432121303210539621b4b3544253954391436342432194602130321053b82154b0544253b3214321213032105396b1542154425363403240213053104310)) = box17606_4_gram22_run0 := by decide +kernel

private def box17606_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram22_run0.bind (run row17606Orientation.signs 32 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321946021303210539684b5926585b421b482534253914373829562406261526342604284214321946021303210539684b5926521b4825342536342853282b19231))).map Grid.toRows)
private def box17606_4_gram22_run32 : Option (Grid 12) := box17606_4_gram22_run32Rows.map Grid.ofRows
private theorem box17606_4_gram22_run32_eq : (box17606_4_gram22_run0.bind (run row17606Orientation.signs 32 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321946021303210539684b5926585b421b482534253914373829562406261526342604284214321946021303210539684b5926521b4825342536342853282b19231)) = box17606_4_gram22_run32 := by decide +kernel

private def box17606_4_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram22_run32.bind (run row17606Orientation.signs 32 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321))).map Grid.toRows)
private def box17606_4_gram22_run64 : Option (Grid 12) := box17606_4_gram22_run64Rows.map Grid.ofRows
private theorem box17606_4_gram22_run64_eq : (box17606_4_gram22_run32.bind (run row17606Orientation.signs 32 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321)) = box17606_4_gram22_run64 := by decide +kernel

private def box17606_4_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram22_run64.bind (run row17606Orientation.signs 32 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b960))).map Grid.toRows)
private def box17606_4_gram22_run96 : Option (Grid 12) := box17606_4_gram22_run96Rows.map Grid.ofRows
private theorem box17606_4_gram22_run96_eq : (box17606_4_gram22_run64.bind (run row17606Orientation.signs 32 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b960)) = box17606_4_gram22_run96 := by decide +kernel

private def box17606_4_gram22_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_4_gram22_run96.bind (run row17606Orientation.signs 4 0x43a9a385a87585b4))).map Grid.toRows)
private def box17606_4_gram22_run128 : Option (Grid 12) := box17606_4_gram22_run128Rows.map Grid.ofRows
private theorem box17606_4_gram22_run128_eq : (box17606_4_gram22_run96.bind (run row17606Orientation.signs 4 0x43a9a385a87585b4)) = box17606_4_gram22_run128 := by decide +kernel

private theorem box17606_4_gram22_run : box17606_4_gram18_right.bind (run row17606Orientation.signs 132 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321946021303210539684b5926585b421b482534253914373829562406261526342604284214321946021303210539684b5926521b4825342536342853282b192314031432121303210539621b4b3544253954391436342432194602130321053b82154b0544253b3214321213032105396b1542154425363403240213053104310) = box17606_4_gram22_run128 :=
  run_from_eq row17606Orientation.signs 32 100 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321946021303210539684b5926585b421b482534253914373829562406261526342604284214321946021303210539684b5926521b4825342536342853282b192314031432121303210539621b4b3544253954391436342432194602130321053b82154b0544253b3214321213032105396b1542154425363403240213053104310 box17606_4_gram22_run0_eq (run_from_eq row17606Orientation.signs 32 68 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321946021303210539684b5926585b421b482534253914373829562406261526342604284214321946021303210539684b5926521b4825342536342853282b19231 box17606_4_gram22_run32_eq (run_from_eq row17606Orientation.signs 32 36 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321 box17606_4_gram22_run64_eq (run_from_eq row17606Orientation.signs 32 4 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b960 box17606_4_gram22_run96_eq (box17606_4_gram22_run128_eq))))

def box17606_4_gram22 : Tree 12 := .close 132 0x43a9a385a87585b4a85375328461432186909460213053103210539684b5a395738585b421b498534253904395625062406261526342614260427532803286b18421432192b0b9609460213053103210539684b57385926585b421b4b0548693b983825342539043956250624062b942b6428642b34263426142b042604282b19231403184214321946021303210539684b5926585b421b482534253914373829562406261526342604284214321946021303210539684b5926521b4825342536342853282b192314031432121303210539621b4b3544253954391436342432194602130321053b82154b0544253b3214321213032105396b1542154425363403240213053104310
private theorem box17606_4_gram22_checked : box17606_4_gram22.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box17606_4_gram22_run (by decide +kernel)

def box17606_4_gram18 : Tree 12 := .split 12 0x403132404310425040524031425043104031431060524052 1 5 (159850790940001) box17606_4_gram19 box17606_4_gram22
private theorem box17606_4_gram18_checked : box17606_4_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box17606_4_gram18_run box17606_4_gram18_left_eq box17606_4_gram18_right_eq box17606_4_gram19_checked box17606_4_gram22_checked

def box17606_4_gram12 : Tree 12 := .split 0 0x0 0 5 (159850790940001) box17606_4_gram13 box17606_4_gram18
private theorem box17606_4_gram12_checked : box17606_4_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box17606_4_gram12_run box17606_4_gram12_left_eq box17606_4_gram12_right_eq box17606_4_gram13_checked box17606_4_gram18_checked

def box17606_4_gram8 : Tree 12 := .split 0 0x0 1 5 (114066519206825) box17606_4_gram9 box17606_4_gram12
private theorem box17606_4_gram8_checked : box17606_4_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_4_gram8_run box17606_4_gram8_left_eq box17606_4_gram8_right_eq box17606_4_gram9_checked box17606_4_gram12_checked

def box17606_4_gram0 : Tree 12 := .split 4 0x2130321021303210 0 5 (114066519206825) box17606_4_gram1 box17606_4_gram8
private theorem box17606_4_gram0_checked : box17606_4_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_4_start = true :=
  Tree.checkToFrom_split_eq box17606_4_gram0_run box17606_4_gram0_left_eq box17606_4_gram0_right_eq box17606_4_gram1_checked box17606_4_gram8_checked

def box17606_4 : CoherenceTree 12 := .box box17606_4_gram0

theorem box17606_4_checked : box17606_4.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box17606_4_gram0)
    box17606_4_start_eq box17606_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
