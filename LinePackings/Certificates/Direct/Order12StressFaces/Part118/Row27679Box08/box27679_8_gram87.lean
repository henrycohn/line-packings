module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

/-! # Gram checks for row 27679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram49_right.bind (run row27679Orientation.signs 3 0xb38471939143))).map Grid.toRows)
private def box27679_8_gram87_run0 : Option (Grid 12) := box27679_8_gram87_run0Rows.map Grid.ofRows
private theorem box27679_8_gram87_run0_eq : (box27679_8_gram49_right.bind (run row27679Orientation.signs 3 0xb38471939143)) = box27679_8_gram87_run0 := by decide +kernel

private theorem box27679_8_gram87_run : box27679_8_gram49_right.bind (run row27679Orientation.signs 3 0xb38471939143) = box27679_8_gram87_run0 :=
  box27679_8_gram87_run0_eq

private def box27679_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram87_run0 0 0 1 7 (-132900287059878) false).map Grid.toRows)
private def box27679_8_gram87_left : Option (Grid 12) := box27679_8_gram87_leftRows.map Grid.ofRows
private theorem box27679_8_gram87_left_eq : splitChild? row27679Orientation.signs box27679_8_gram87_run0 0 0 1 7 (-132900287059878) false = box27679_8_gram87_left := by decide +kernel

private def box27679_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram87_run0 0 0 1 7 (-132900287059878) true).map Grid.toRows)
private def box27679_8_gram87_right : Option (Grid 12) := box27679_8_gram87_rightRows.map Grid.ofRows
private theorem box27679_8_gram87_right_eq : splitChild? row27679Orientation.signs box27679_8_gram87_run0 0 0 1 7 (-132900287059878) true = box27679_8_gram87_right := by decide +kernel

private def box27679_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram87_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_8_gram88_run0 : Option (Grid 12) := box27679_8_gram88_run0Rows.map Grid.ofRows
private theorem box27679_8_gram88_run0_eq : (box27679_8_gram87_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_8_gram88_run0 := by decide +kernel

private theorem box27679_8_gram88_run : box27679_8_gram87_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_8_gram88_run0 :=
  box27679_8_gram88_run0_eq

def box27679_8_gram88 : Tree 12 := .close 1 0x7341
private theorem box27679_8_gram88_checked : box27679_8_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram87_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram88_run (by decide +kernel)

private def box27679_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram87_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_8_gram89_run0 : Option (Grid 12) := box27679_8_gram89_run0Rows.map Grid.ofRows
private theorem box27679_8_gram89_run0_eq : (box27679_8_gram87_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_8_gram89_run0 := by decide +kernel

private theorem box27679_8_gram89_run : box27679_8_gram87_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_8_gram89_run0 :=
  box27679_8_gram89_run0_eq

private def box27679_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram89_run0 0 0 3 4 (184875922011441) false).map Grid.toRows)
private def box27679_8_gram89_left : Option (Grid 12) := box27679_8_gram89_leftRows.map Grid.ofRows
private theorem box27679_8_gram89_left_eq : splitChild? row27679Orientation.signs box27679_8_gram89_run0 0 0 3 4 (184875922011441) false = box27679_8_gram89_left := by decide +kernel

private def box27679_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram89_run0 0 0 3 4 (184875922011441) true).map Grid.toRows)
private def box27679_8_gram89_right : Option (Grid 12) := box27679_8_gram89_rightRows.map Grid.ofRows
private theorem box27679_8_gram89_right_eq : splitChild? row27679Orientation.signs box27679_8_gram89_run0 0 0 3 4 (184875922011441) true = box27679_8_gram89_right := by decide +kernel

private def box27679_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram89_left.bind (run row27679Orientation.signs 6 0xb490b0839143904380434031))).map Grid.toRows)
private def box27679_8_gram90_run0 : Option (Grid 12) := box27679_8_gram90_run0Rows.map Grid.ofRows
private theorem box27679_8_gram90_run0_eq : (box27679_8_gram89_left.bind (run row27679Orientation.signs 6 0xb490b0839143904380434031)) = box27679_8_gram90_run0 := by decide +kernel

private theorem box27679_8_gram90_run : box27679_8_gram89_left.bind (run row27679Orientation.signs 6 0xb490b0839143904380434031) = box27679_8_gram90_run0 :=
  box27679_8_gram90_run0_eq

private def box27679_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram90_run0 0 0 1 7 (-116222130220315) false).map Grid.toRows)
private def box27679_8_gram90_left : Option (Grid 12) := box27679_8_gram90_leftRows.map Grid.ofRows
private theorem box27679_8_gram90_left_eq : splitChild? row27679Orientation.signs box27679_8_gram90_run0 0 0 1 7 (-116222130220315) false = box27679_8_gram90_left := by decide +kernel

private def box27679_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram90_run0 0 0 1 7 (-116222130220315) true).map Grid.toRows)
private def box27679_8_gram90_right : Option (Grid 12) := box27679_8_gram90_rightRows.map Grid.ofRows
private theorem box27679_8_gram90_right_eq : splitChild? row27679Orientation.signs box27679_8_gram90_run0 0 0 1 7 (-116222130220315) true = box27679_8_gram90_right := by decide +kernel

private def box27679_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram90_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a75296b584957392735273857154715371b49075bab5a7b584b08485715471b790b490974075bab584b084857390735471b790b4903270974075bab584b084b79390738073804370435471854170314031b490974075bab584b084b79381938573847398439743914390435471437132717341973175317031))).map Grid.toRows)
private def box27679_8_gram91_run0 : Option (Grid 12) := box27679_8_gram91_run0Rows.map Grid.ofRows
private theorem box27679_8_gram91_run0_eq : (box27679_8_gram90_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a75296b584957392735273857154715371b49075bab5a7b584b08485715471b790b490974075bab584b084857390735471b790b4903270974075bab584b084b79390738073804370435471854170314031b490974075bab584b084b79381938573847398439743914390435471437132717341973175317031)) = box27679_8_gram91_run0 := by decide +kernel

private def box27679_8_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram91_run0.bind (run row27679Orientation.signs 32 0x7352537175bab5a75296b584957392735273857154715371b49075bab5a7b584b08485715471b790b490974075bab584b084857390735471b790b49032709740))).map Grid.toRows)
private def box27679_8_gram91_run32 : Option (Grid 12) := box27679_8_gram91_run32Rows.map Grid.ofRows
private theorem box27679_8_gram91_run32_eq : (box27679_8_gram91_run0.bind (run row27679Orientation.signs 32 0x7352537175bab5a75296b584957392735273857154715371b49075bab5a7b584b08485715471b790b490974075bab584b084857390735471b790b49032709740)) = box27679_8_gram91_run32 := by decide +kernel

private theorem box27679_8_gram91_run : box27679_8_gram90_left.bind (run row27679Orientation.signs 64 0x7352537175bab5a75296b584957392735273857154715371b49075bab5a7b584b08485715471b790b490974075bab584b084857390735471b790b4903270974075bab584b084b79390738073804370435471854170314031b490974075bab584b084b79381938573847398439743914390435471437132717341973175317031) = box27679_8_gram91_run32 :=
  run_from_eq row27679Orientation.signs 32 32 0x7352537175bab5a75296b584957392735273857154715371b49075bab5a7b584b08485715471b790b490974075bab584b084857390735471b790b4903270974075bab584b084b79390738073804370435471854170314031b490974075bab584b084b79381938573847398439743914390435471437132717341973175317031 box27679_8_gram91_run0_eq (box27679_8_gram91_run32_eq)

def box27679_8_gram91 : Tree 12 := .close 64 0x7352537175bab5a75296b584957392735273857154715371b49075bab5a7b584b08485715471b790b490974075bab584b084857390735471b790b4903270974075bab584b084b79390738073804370435471854170314031b490974075bab584b084b79381938573847398439743914390435471437132717341973175317031
private theorem box27679_8_gram91_checked : box27679_8_gram91.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram91_run (by decide +kernel)

private def box27679_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram90_right.bind (run row27679Orientation.signs 3 0x703154717341))).map Grid.toRows)
private def box27679_8_gram92_run0 : Option (Grid 12) := box27679_8_gram92_run0Rows.map Grid.ofRows
private theorem box27679_8_gram92_run0_eq : (box27679_8_gram90_right.bind (run row27679Orientation.signs 3 0x703154717341)) = box27679_8_gram92_run0 := by decide +kernel

private theorem box27679_8_gram92_run : box27679_8_gram90_right.bind (run row27679Orientation.signs 3 0x703154717341) = box27679_8_gram92_run0 :=
  box27679_8_gram92_run0_eq

private def box27679_8_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram92_run0 0 0 3 4 (175952139234042) false).map Grid.toRows)
private def box27679_8_gram92_left : Option (Grid 12) := box27679_8_gram92_leftRows.map Grid.ofRows
private theorem box27679_8_gram92_left_eq : splitChild? row27679Orientation.signs box27679_8_gram92_run0 0 0 3 4 (175952139234042) false = box27679_8_gram92_left := by decide +kernel

private def box27679_8_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram92_run0 0 0 3 4 (175952139234042) true).map Grid.toRows)
private def box27679_8_gram92_right : Option (Grid 12) := box27679_8_gram92_rightRows.map Grid.ofRows
private theorem box27679_8_gram92_right_eq : splitChild? row27679Orientation.signs box27679_8_gram92_run0 0 0 3 4 (175952139234042) true = box27679_8_gram92_right := by decide +kernel

private def box27679_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram92_left.bind (run row27679Orientation.signs 32 0x75bab54054715041b790b49075bab0845471b54075ba54715041b490b54075ba5471b54075ba54715041b790b54075ba5471b54075bab084b790b490b540b084b490b084b49097409140b084819384739843914390438043704150414031))).map Grid.toRows)
private def box27679_8_gram93_run0 : Option (Grid 12) := box27679_8_gram93_run0Rows.map Grid.ofRows
private theorem box27679_8_gram93_run0_eq : (box27679_8_gram92_left.bind (run row27679Orientation.signs 32 0x75bab54054715041b790b49075bab0845471b54075ba54715041b490b54075ba5471b54075ba54715041b790b54075ba5471b54075bab084b790b490b540b084b490b084b49097409140b084819384739843914390438043704150414031)) = box27679_8_gram93_run0 := by decide +kernel

private def box27679_8_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram93_run0.bind (run row27679Orientation.signs 15 0x75bab54054715041b790b49075bab0845471b54075ba54715041b490b540))).map Grid.toRows)
private def box27679_8_gram93_run32 : Option (Grid 12) := box27679_8_gram93_run32Rows.map Grid.ofRows
private theorem box27679_8_gram93_run32_eq : (box27679_8_gram93_run0.bind (run row27679Orientation.signs 15 0x75bab54054715041b790b49075bab0845471b54075ba54715041b490b540)) = box27679_8_gram93_run32 := by decide +kernel

private theorem box27679_8_gram93_run : box27679_8_gram92_left.bind (run row27679Orientation.signs 47 0x75bab54054715041b790b49075bab0845471b54075ba54715041b490b54075ba5471b54075ba54715041b790b54075ba5471b54075bab084b790b490b540b084b490b084b49097409140b084819384739843914390438043704150414031) = box27679_8_gram93_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x75bab54054715041b790b49075bab0845471b54075ba54715041b490b54075ba5471b54075ba54715041b790b54075ba5471b54075bab084b790b490b540b084b490b084b49097409140b084819384739843914390438043704150414031 box27679_8_gram93_run0_eq (box27679_8_gram93_run32_eq)

private def box27679_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram93_run32 0 0 1 7 (-107883051800534) false).map Grid.toRows)
private def box27679_8_gram93_left : Option (Grid 12) := box27679_8_gram93_leftRows.map Grid.ofRows
private theorem box27679_8_gram93_left_eq : splitChild? row27679Orientation.signs box27679_8_gram93_run32 0 0 1 7 (-107883051800534) false = box27679_8_gram93_left := by decide +kernel

private def box27679_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram93_run32 0 0 1 7 (-107883051800534) true).map Grid.toRows)
private def box27679_8_gram93_right : Option (Grid 12) := box27679_8_gram93_rightRows.map Grid.ofRows
private theorem box27679_8_gram93_right_eq : splitChild? row27679Orientation.signs box27679_8_gram93_run32 0 0 1 7 (-107883051800534) true = box27679_8_gram93_right := by decide +kernel

private def box27679_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram93_left.bind (run row27679Orientation.signs 32 0x73525371327075bab5a775965296b584927352737653763295718571547153717031b790b4903270974075bab584b084b793b783847385715471974173417041973175317031))).map Grid.toRows)
private def box27679_8_gram94_run0 : Option (Grid 12) := box27679_8_gram94_run0Rows.map Grid.ofRows
private theorem box27679_8_gram94_run0_eq : (box27679_8_gram93_left.bind (run row27679Orientation.signs 32 0x73525371327075bab5a775965296b584927352737653763295718571547153717031b790b4903270974075bab584b084b793b783847385715471974173417041973175317031)) = box27679_8_gram94_run0 := by decide +kernel

private def box27679_8_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram94_run0.bind (run row27679Orientation.signs 3 0x735253713270))).map Grid.toRows)
private def box27679_8_gram94_run32 : Option (Grid 12) := box27679_8_gram94_run32Rows.map Grid.ofRows
private theorem box27679_8_gram94_run32_eq : (box27679_8_gram94_run0.bind (run row27679Orientation.signs 3 0x735253713270)) = box27679_8_gram94_run32 := by decide +kernel

private theorem box27679_8_gram94_run : box27679_8_gram93_left.bind (run row27679Orientation.signs 35 0x73525371327075bab5a775965296b584927352737653763295718571547153717031b790b4903270974075bab584b084b793b783847385715471974173417041973175317031) = box27679_8_gram94_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x73525371327075bab5a775965296b584927352737653763295718571547153717031b790b4903270974075bab584b084b793b783847385715471974173417041973175317031 box27679_8_gram94_run0_eq (box27679_8_gram94_run32_eq)

def box27679_8_gram94 : Tree 12 := .close 35 0x73525371327075bab5a775965296b584927352737653763295718571547153717031b790b4903270974075bab584b084b793b783847385715471974173417041973175317031
private theorem box27679_8_gram94_checked : box27679_8_gram94.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram93_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram94_run (by decide +kernel)

private def box27679_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram93_right.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b5849273527376329571857154715371b790b4903270974075ba7596763295717031b79032709740b540b0848473547197417341704150417031))).map Grid.toRows)
private def box27679_8_gram95_run0 : Option (Grid 12) := box27679_8_gram95_run0Rows.map Grid.ofRows
private theorem box27679_8_gram95_run0_eq : (box27679_8_gram93_right.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b5849273527376329571857154715371b790b4903270974075ba7596763295717031b79032709740b540b0848473547197417341704150417031)) = box27679_8_gram95_run0 := by decide +kernel

private def box27679_8_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram95_run0.bind (run row27679Orientation.signs 3 0x7352537175ba))).map Grid.toRows)
private def box27679_8_gram95_run32 : Option (Grid 12) := box27679_8_gram95_run32Rows.map Grid.ofRows
private theorem box27679_8_gram95_run32_eq : (box27679_8_gram95_run0.bind (run row27679Orientation.signs 3 0x7352537175ba)) = box27679_8_gram95_run32 := by decide +kernel

private theorem box27679_8_gram95_run : box27679_8_gram93_right.bind (run row27679Orientation.signs 35 0x7352537175bab5a775965296b5849273527376329571857154715371b790b4903270974075ba7596763295717031b79032709740b540b0848473547197417341704150417031) = box27679_8_gram95_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x7352537175bab5a775965296b5849273527376329571857154715371b790b4903270974075ba7596763295717031b79032709740b540b0848473547197417341704150417031 box27679_8_gram95_run0_eq (box27679_8_gram95_run32_eq)

def box27679_8_gram95 : Tree 12 := .close 35 0x7352537175bab5a775965296b5849273527376329571857154715371b790b4903270974075ba7596763295717031b79032709740b540b0848473547197417341704150417031
private theorem box27679_8_gram95_checked : box27679_8_gram95.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram93_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram95_run (by decide +kernel)

def box27679_8_gram93 : Tree 12 := .split 47 0x75bab54054715041b790b49075bab0845471b54075ba54715041b490b54075ba5471b54075ba54715041b790b54075ba5471b54075bab084b790b490b540b084b490b084b49097409140b084819384739843914390438043704150414031 1 7 (-107883051800534) box27679_8_gram94 box27679_8_gram95
private theorem box27679_8_gram93_checked : box27679_8_gram93.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram92_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram93_run box27679_8_gram93_left_eq box27679_8_gram93_right_eq box27679_8_gram94_checked box27679_8_gram95_checked

private def box27679_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram92_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_8_gram96_run0 : Option (Grid 12) := box27679_8_gram96_run0Rows.map Grid.ofRows
private theorem box27679_8_gram96_run0_eq : (box27679_8_gram92_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_8_gram96_run0 := by decide +kernel

private theorem box27679_8_gram96_run : box27679_8_gram92_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_8_gram96_run0 :=
  box27679_8_gram96_run0_eq

def box27679_8_gram96 : Tree 12 := .close 1 0x7043
private theorem box27679_8_gram96_checked : box27679_8_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram92_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram96_run (by decide +kernel)

def box27679_8_gram92 : Tree 12 := .split 3 0x703154717341 3 4 (175952139234042) box27679_8_gram93 box27679_8_gram96
private theorem box27679_8_gram92_checked : box27679_8_gram92.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram90_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram92_run box27679_8_gram92_left_eq box27679_8_gram92_right_eq box27679_8_gram93_checked box27679_8_gram96_checked

def box27679_8_gram90 : Tree 12 := .split 6 0xb490b0839143904380434031 1 7 (-116222130220315) box27679_8_gram91 box27679_8_gram92
private theorem box27679_8_gram90_checked : box27679_8_gram90.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram89_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram90_run box27679_8_gram90_left_eq box27679_8_gram90_right_eq box27679_8_gram91_checked box27679_8_gram92_checked

private def box27679_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram89_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_8_gram97_run0 : Option (Grid 12) := box27679_8_gram97_run0Rows.map Grid.ofRows
private theorem box27679_8_gram97_run0_eq : (box27679_8_gram89_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_8_gram97_run0 := by decide +kernel

private theorem box27679_8_gram97_run : box27679_8_gram89_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_8_gram97_run0 :=
  box27679_8_gram97_run0_eq

def box27679_8_gram97 : Tree 12 := .close 1 0x7043
private theorem box27679_8_gram97_checked : box27679_8_gram97.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram89_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram97_run (by decide +kernel)

def box27679_8_gram89 : Tree 12 := .split 1 0x7341 3 4 (184875922011441) box27679_8_gram90 box27679_8_gram97
private theorem box27679_8_gram89_checked : box27679_8_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram87_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram89_run box27679_8_gram89_left_eq box27679_8_gram89_right_eq box27679_8_gram90_checked box27679_8_gram97_checked

def box27679_8_gram87 : Tree 12 := .split 3 0xb38471939143 1 7 (-132900287059878) box27679_8_gram88 box27679_8_gram89
theorem box27679_8_gram87_checked : box27679_8_gram87.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram87_run box27679_8_gram87_left_eq box27679_8_gram87_right_eq box27679_8_gram88_checked box27679_8_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
