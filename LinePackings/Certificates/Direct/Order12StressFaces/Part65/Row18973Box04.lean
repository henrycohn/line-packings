module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18973 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18973_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18973Pattern row18973Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18973_4_start : Option (Grid 12) := box18973_4_startRows.map Grid.ofRows
private theorem box18973_4_start_eq : (some (angleStart row18973Pattern row18973Cuts (208221114021707, 208590549928640))) = box18973_4_start := by decide +kernel

private def box18973_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_4_start.bind (run row18973Orientation.signs 32 0x2130321075baa4b7ba9791b481b42153ba71b971b47161302130321095a7a19775b491b471b46194b174215374b1b971b4712130321091b7648791b471b487639853215365a26032b971b471326021303210))).map Grid.toRows)
private def box18973_4_gram0_run0 : Option (Grid 12) := box18973_4_gram0_run0Rows.map Grid.ofRows
private theorem box18973_4_gram0_run0_eq : (box18973_4_start.bind (run row18973Orientation.signs 32 0x2130321075baa4b7ba9791b481b42153ba71b971b47161302130321095a7a19775b491b471b46194b174215374b1b971b4712130321091b7648791b471b487639853215365a26032b971b471326021303210)) = box18973_4_gram0_run0 := by decide +kernel

private def box18973_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_4_gram0_run0.bind (run row18973Orientation.signs 9 0x2130321075baa4b7ba9791b481b42153ba71))).map Grid.toRows)
private def box18973_4_gram0_run32 : Option (Grid 12) := box18973_4_gram0_run32Rows.map Grid.ofRows
private theorem box18973_4_gram0_run32_eq : (box18973_4_gram0_run0.bind (run row18973Orientation.signs 9 0x2130321075baa4b7ba9791b481b42153ba71)) = box18973_4_gram0_run32 := by decide +kernel

private theorem box18973_4_gram0_run : box18973_4_start.bind (run row18973Orientation.signs 41 0x2130321075baa4b7ba9791b481b42153ba71b971b47161302130321095a7a19775b491b471b46194b174215374b1b971b4712130321091b7648791b471b487639853215365a26032b971b471326021303210) = box18973_4_gram0_run32 :=
  run_from_eq row18973Orientation.signs 32 9 0x2130321075baa4b7ba9791b481b42153ba71b971b47161302130321095a7a19775b491b471b46194b174215374b1b971b4712130321091b7648791b471b487639853215365a26032b971b471326021303210 box18973_4_gram0_run0_eq (box18973_4_gram0_run32_eq)

private def box18973_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_4_gram0_run32 0 0 7 8 (125780291699086) false).map Grid.toRows)
private def box18973_4_gram0_left : Option (Grid 12) := box18973_4_gram0_leftRows.map Grid.ofRows
private theorem box18973_4_gram0_left_eq : splitChild? row18973Orientation.signs box18973_4_gram0_run32 0 0 7 8 (125780291699086) false = box18973_4_gram0_left := by decide +kernel

private def box18973_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_4_gram0_run32 0 0 7 8 (125780291699086) true).map Grid.toRows)
private def box18973_4_gram0_right : Option (Grid 12) := box18973_4_gram0_rightRows.map Grid.ofRows
private theorem box18973_4_gram0_right_eq : splitChild? row18973Orientation.signs box18973_4_gram0_run32 0 0 7 8 (125780291699086) true = box18973_4_gram0_right := by decide +kernel

private def box18973_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_4_gram0_left.bind (run row18973Orientation.signs 29 0x95a392a340312130321043a9a3b793b7857321536532603243b1b3412130321043a993b7b387215387b12130321081b781732153936121303210))).map Grid.toRows)
private def box18973_4_gram1_run0 : Option (Grid 12) := box18973_4_gram1_run0Rows.map Grid.ofRows
private theorem box18973_4_gram1_run0_eq : (box18973_4_gram0_left.bind (run row18973Orientation.signs 29 0x95a392a340312130321043a9a3b793b7857321536532603243b1b3412130321043a993b7b387215387b12130321081b781732153936121303210)) = box18973_4_gram1_run0 := by decide +kernel

private theorem box18973_4_gram1_run : box18973_4_gram0_left.bind (run row18973Orientation.signs 29 0x95a392a340312130321043a9a3b793b7857321536532603243b1b3412130321043a993b7b387215387b12130321081b781732153936121303210) = box18973_4_gram1_run0 :=
  box18973_4_gram1_run0_eq

private def box18973_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_4_gram1_run0 0 0 8 9 (95905357529277) false).map Grid.toRows)
private def box18973_4_gram1_left : Option (Grid 12) := box18973_4_gram1_leftRows.map Grid.ofRows
private theorem box18973_4_gram1_left_eq : splitChild? row18973Orientation.signs box18973_4_gram1_run0 0 0 8 9 (95905357529277) false = box18973_4_gram1_left := by decide +kernel

private def box18973_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18973Orientation.signs box18973_4_gram1_run0 0 0 8 9 (95905357529277) true).map Grid.toRows)
private def box18973_4_gram1_right : Option (Grid 12) := box18973_4_gram1_rightRows.map Grid.ofRows
private theorem box18973_4_gram1_right_eq : splitChild? row18973Orientation.signs box18973_4_gram1_run0 0 0 8 9 (95905357529277) true = box18973_4_gram1_right := by decide +kernel

private def box18973_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_4_gram1_left.bind (run row18973Orientation.signs 27 0xa6323261632121303210a3b7216363a26132b34121303210216363a22130321021636132213061203210216361206184608464988194))).map Grid.toRows)
private def box18973_4_gram2_run0 : Option (Grid 12) := box18973_4_gram2_run0Rows.map Grid.ofRows
private theorem box18973_4_gram2_run0_eq : (box18973_4_gram1_left.bind (run row18973Orientation.signs 27 0xa6323261632121303210a3b7216363a26132b34121303210216363a22130321021636132213061203210216361206184608464988194)) = box18973_4_gram2_run0 := by decide +kernel

private theorem box18973_4_gram2_run : box18973_4_gram1_left.bind (run row18973Orientation.signs 27 0xa6323261632121303210a3b7216363a26132b34121303210216363a22130321021636132213061203210216361206184608464988194) = box18973_4_gram2_run0 :=
  box18973_4_gram2_run0_eq

def box18973_4_gram2 : Tree 12 := .close 27 0xa6323261632121303210a3b7216363a26132b34121303210216363a22130321021636132213061203210216361206184608464988194
private theorem box18973_4_gram2_checked : box18973_4_gram2.checkToFrom row18973Orientation.signs (fun _ => false) box18973_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box18973_4_gram2_run (by decide +kernel)

private def box18973_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_4_gram1_right.bind (run row18973Orientation.signs 8 0x75a995a79586856275b975a982969586))).map Grid.toRows)
private def box18973_4_gram3_run0 : Option (Grid 12) := box18973_4_gram3_run0Rows.map Grid.ofRows
private theorem box18973_4_gram3_run0_eq : (box18973_4_gram1_right.bind (run row18973Orientation.signs 8 0x75a995a79586856275b975a982969586)) = box18973_4_gram3_run0 := by decide +kernel

private theorem box18973_4_gram3_run : box18973_4_gram1_right.bind (run row18973Orientation.signs 8 0x75a995a79586856275b975a982969586) = box18973_4_gram3_run0 :=
  box18973_4_gram3_run0_eq

def box18973_4_gram3 : Tree 12 := .close 8 0x75a995a79586856275b975a982969586
private theorem box18973_4_gram3_checked : box18973_4_gram3.checkToFrom row18973Orientation.signs (fun _ => false) box18973_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box18973_4_gram3_run (by decide +kernel)

def box18973_4_gram1 : Tree 12 := .split 29 0x95a392a340312130321043a9a3b793b7857321536532603243b1b3412130321043a993b7b387215387b12130321081b781732153936121303210 8 9 (95905357529277) box18973_4_gram2 box18973_4_gram3
private theorem box18973_4_gram1_checked : box18973_4_gram1.checkToFrom row18973Orientation.signs (fun _ => false) box18973_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18973_4_gram1_run box18973_4_gram1_left_eq box18973_4_gram1_right_eq box18973_4_gram2_checked box18973_4_gram3_checked

private def box18973_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_4_gram0_right.bind (run row18973Orientation.signs 32 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b46194768421636532613274b1b691b971b4712130321075b995a775a64296b1a5a16591b4619476847183216361a2653274b1b97121306120321075b9a1b995a775a691b481b4a16321636532b47121306120321075b995a775a661947684608471832153653260322130321075b995a7648775a6817476832153653221303210))).map Grid.toRows)
private def box18973_4_gram4_run0 : Option (Grid 12) := box18973_4_gram4_run0Rows.map Grid.ofRows
private theorem box18973_4_gram4_run0_eq : (box18973_4_gram0_right.bind (run row18973Orientation.signs 32 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b46194768421636532613274b1b691b971b4712130321075b995a775a64296b1a5a16591b4619476847183216361a2653274b1b97121306120321075b9a1b995a775a691b481b4a16321636532b47121306120321075b995a775a661947684608471832153653260322130321075b995a7648775a6817476832153653221303210)) = box18973_4_gram4_run0 := by decide +kernel

private def box18973_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_4_gram4_run0.bind (run row18973Orientation.signs 32 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b46194768421636532613274b1b691b971b4712130321075b995a775a64296b1a5a16591b4619476847183216361a2653274b1b97121306120321075b9a1b995a7))).map Grid.toRows)
private def box18973_4_gram4_run32 : Option (Grid 12) := box18973_4_gram4_run32Rows.map Grid.ofRows
private theorem box18973_4_gram4_run32_eq : (box18973_4_gram4_run0.bind (run row18973Orientation.signs 32 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b46194768421636532613274b1b691b971b4712130321075b995a775a64296b1a5a16591b4619476847183216361a2653274b1b97121306120321075b9a1b995a7)) = box18973_4_gram4_run32 := by decide +kernel

private def box18973_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_4_gram4_run32.bind (run row18973Orientation.signs 32 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b4))).map Grid.toRows)
private def box18973_4_gram4_run64 : Option (Grid 12) := box18973_4_gram4_run64Rows.map Grid.ofRows
private theorem box18973_4_gram4_run64_eq : (box18973_4_gram4_run32.bind (run row18973Orientation.signs 32 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b4)) = box18973_4_gram4_run64 := by decide +kernel

private def box18973_4_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_4_gram4_run64.bind (run row18973Orientation.signs 19 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b4))).map Grid.toRows)
private def box18973_4_gram4_run96 : Option (Grid 12) := box18973_4_gram4_run96Rows.map Grid.ofRows
private theorem box18973_4_gram4_run96_eq : (box18973_4_gram4_run64.bind (run row18973Orientation.signs 19 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b4)) = box18973_4_gram4_run96 := by decide +kernel

private theorem box18973_4_gram4_run : box18973_4_gram0_right.bind (run row18973Orientation.signs 115 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b46194768421636532613274b1b691b971b4712130321075b995a775a64296b1a5a16591b4619476847183216361a2653274b1b97121306120321075b9a1b995a775a691b481b4a16321636532b47121306120321075b995a775a661947684608471832153653260322130321075b995a7648775a6817476832153653221303210) = box18973_4_gram4_run96 :=
  run_from_eq row18973Orientation.signs 32 83 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b46194768421636532613274b1b691b971b4712130321075b995a775a64296b1a5a16591b4619476847183216361a2653274b1b97121306120321075b9a1b995a775a691b481b4a16321636532b47121306120321075b995a775a661947684608471832153653260322130321075b995a7648775a6817476832153653221303210 box18973_4_gram4_run0_eq (run_from_eq row18973Orientation.signs 32 51 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b46194768421636532613274b1b691b971b4712130321075b995a775a64296b1a5a16591b4619476847183216361a2653274b1b97121306120321075b9a1b995a7 box18973_4_gram4_run32_eq (run_from_eq row18973Orientation.signs 32 19 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b4 box18973_4_gram4_run64_eq (box18973_4_gram4_run96_eq)))

def box18973_4_gram4 : Tree 12 := .close 115 0x21656594216363a2615265326591534143212130321054b943a995b775a65476427676a575b461942163725363a2a632653274b12130321075b995b775a65496b1a5a16591b46194a2637263a1632163a63265326132b97193612130321076b895a775a691b46194768421636532613274b1b691b971b4712130321075b995a775a64296b1a5a16591b4619476847183216361a2653274b1b97121306120321075b9a1b995a775a691b481b4a16321636532b47121306120321075b995a775a661947684608471832153653260322130321075b995a7648775a6817476832153653221303210
private theorem box18973_4_gram4_checked : box18973_4_gram4.checkToFrom row18973Orientation.signs (fun _ => false) box18973_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box18973_4_gram4_run (by decide +kernel)

def box18973_4_gram0 : Tree 12 := .split 41 0x2130321075baa4b7ba9791b481b42153ba71b971b47161302130321095a7a19775b491b471b46194b174215374b1b971b4712130321091b7648791b471b487639853215365a26032b971b471326021303210 7 8 (125780291699086) box18973_4_gram1 box18973_4_gram4
private theorem box18973_4_gram0_checked : box18973_4_gram0.checkToFrom row18973Orientation.signs (fun _ => false) box18973_4_start = true :=
  Tree.checkToFrom_split_eq box18973_4_gram0_run box18973_4_gram0_left_eq box18973_4_gram0_right_eq box18973_4_gram1_checked box18973_4_gram4_checked

def box18973_4 : CoherenceTree 12 := .box box18973_4_gram0

theorem box18973_4_checked : box18973_4.withAngles row18973Pattern row18973Orientation.signs row18973Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18973Pattern) (s := row18973Orientation.signs) (cuts := row18973Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18973_4_gram0)
    box18973_4_start_eq box18973_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
