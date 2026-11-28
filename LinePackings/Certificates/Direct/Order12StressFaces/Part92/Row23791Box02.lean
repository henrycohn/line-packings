module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23791_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box23791_2_start : Option (Grid 12) := box23791_2_startRows.map Grid.ofRows
private theorem box23791_2_start_eq : (some (angleStart row23791Pattern row23791Cuts (204526754952379, 204896190859312))) = box23791_2_start := by decide +kernel

private def box23791_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_start.bind (run row23791Orientation.signs 2 0x21602130))).map Grid.toRows)
private def box23791_2_gram0_run0 : Option (Grid 12) := box23791_2_gram0_run0Rows.map Grid.ofRows
private theorem box23791_2_gram0_run0_eq : (box23791_2_start.bind (run row23791Orientation.signs 2 0x21602130)) = box23791_2_gram0_run0 := by decide +kernel

private theorem box23791_2_gram0_run : box23791_2_start.bind (run row23791Orientation.signs 2 0x21602130) = box23791_2_gram0_run0 :=
  box23791_2_gram0_run0_eq

private def box23791_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram0_run0 0 0 0 7 (115935703573365) false).map Grid.toRows)
private def box23791_2_gram0_left : Option (Grid 12) := box23791_2_gram0_leftRows.map Grid.ofRows
private theorem box23791_2_gram0_left_eq : splitChild? row23791Orientation.signs box23791_2_gram0_run0 0 0 0 7 (115935703573365) false = box23791_2_gram0_left := by decide +kernel

private def box23791_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram0_run0 0 0 0 7 (115935703573365) true).map Grid.toRows)
private def box23791_2_gram0_right : Option (Grid 12) := box23791_2_gram0_rightRows.map Grid.ofRows
private theorem box23791_2_gram0_right_eq : splitChild? row23791Orientation.signs box23791_2_gram0_run0 0 0 0 7 (115935703573365) true = box23791_2_gram0_right := by decide +kernel

private def box23791_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram0_left.bind (run row23791Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box23791_2_gram1_run0 : Option (Grid 12) := box23791_2_gram1_run0Rows.map Grid.ofRows
private theorem box23791_2_gram1_run0_eq : (box23791_2_gram0_left.bind (run row23791Orientation.signs 4 0x2130321021303210)) = box23791_2_gram1_run0 := by decide +kernel

private theorem box23791_2_gram1_run : box23791_2_gram0_left.bind (run row23791Orientation.signs 4 0x2130321021303210) = box23791_2_gram1_run0 :=
  box23791_2_gram1_run0_eq

private def box23791_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram1_run0 0 0 0 7 (71455470492932) false).map Grid.toRows)
private def box23791_2_gram1_left : Option (Grid 12) := box23791_2_gram1_leftRows.map Grid.ofRows
private theorem box23791_2_gram1_left_eq : splitChild? row23791Orientation.signs box23791_2_gram1_run0 0 0 0 7 (71455470492932) false = box23791_2_gram1_left := by decide +kernel

private def box23791_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram1_run0 0 0 0 7 (71455470492932) true).map Grid.toRows)
private def box23791_2_gram1_right : Option (Grid 12) := box23791_2_gram1_rightRows.map Grid.ofRows
private theorem box23791_2_gram1_right_eq : splitChild? row23791Orientation.signs box23791_2_gram1_run0 0 0 0 7 (71455470492932) true = box23791_2_gram1_right := by decide +kernel

private def box23791_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram1_left.bind (run row23791Orientation.signs 9 0x762060727062769097607620768197507120))).map Grid.toRows)
private def box23791_2_gram2_run0 : Option (Grid 12) := box23791_2_gram2_run0Rows.map Grid.ofRows
private theorem box23791_2_gram2_run0_eq : (box23791_2_gram1_left.bind (run row23791Orientation.signs 9 0x762060727062769097607620768197507120)) = box23791_2_gram2_run0 := by decide +kernel

private theorem box23791_2_gram2_run : box23791_2_gram1_left.bind (run row23791Orientation.signs 9 0x762060727062769097607620768197507120) = box23791_2_gram2_run0 :=
  box23791_2_gram2_run0_eq

def box23791_2_gram2 : Tree 12 := .close 9 0x762060727062769097607620768197507120
private theorem box23791_2_gram2_checked : box23791_2_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box23791_2_gram2_run (by decide +kernel)

private theorem box23791_2_gram3_run : box23791_2_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_2_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_2_gram1_right

private def box23791_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram1_right 0 0 1 2 (78994580998040) false).map Grid.toRows)
private def box23791_2_gram3_left : Option (Grid 12) := box23791_2_gram3_leftRows.map Grid.ofRows
private theorem box23791_2_gram3_left_eq : splitChild? row23791Orientation.signs box23791_2_gram1_right 0 0 1 2 (78994580998040) false = box23791_2_gram3_left := by decide +kernel

private def box23791_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram1_right 0 0 1 2 (78994580998040) true).map Grid.toRows)
private def box23791_2_gram3_right : Option (Grid 12) := box23791_2_gram3_rightRows.map Grid.ofRows
private theorem box23791_2_gram3_right_eq : splitChild? row23791Orientation.signs box23791_2_gram1_right 0 0 1 2 (78994580998040) true = box23791_2_gram3_right := by decide +kernel

private def box23791_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram3_left.bind (run row23791Orientation.signs 29 0x81328261806192836432813264818261923163528132826132109863216061526052532150212160635260525321502191607320612042103210))).map Grid.toRows)
private def box23791_2_gram4_run0 : Option (Grid 12) := box23791_2_gram4_run0Rows.map Grid.ofRows
private theorem box23791_2_gram4_run0_eq : (box23791_2_gram3_left.bind (run row23791Orientation.signs 29 0x81328261806192836432813264818261923163528132826132109863216061526052532150212160635260525321502191607320612042103210)) = box23791_2_gram4_run0 := by decide +kernel

private theorem box23791_2_gram4_run : box23791_2_gram3_left.bind (run row23791Orientation.signs 29 0x81328261806192836432813264818261923163528132826132109863216061526052532150212160635260525321502191607320612042103210) = box23791_2_gram4_run0 :=
  box23791_2_gram4_run0_eq

private def box23791_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram4_run0 0 0 0 7 (93695587033148) false).map Grid.toRows)
private def box23791_2_gram4_left : Option (Grid 12) := box23791_2_gram4_leftRows.map Grid.ofRows
private theorem box23791_2_gram4_left_eq : splitChild? row23791Orientation.signs box23791_2_gram4_run0 0 0 0 7 (93695587033148) false = box23791_2_gram4_left := by decide +kernel

private def box23791_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram4_run0 0 0 0 7 (93695587033148) true).map Grid.toRows)
private def box23791_2_gram4_right : Option (Grid 12) := box23791_2_gram4_rightRows.map Grid.ofRows
private theorem box23791_2_gram4_right_eq : splitChild? row23791Orientation.signs box23791_2_gram4_run0 0 0 0 7 (93695587033148) true = box23791_2_gram4_right := by decide +kernel

private def box23791_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram4_left.bind (run row23791Orientation.signs 26 0x3170731071a47453a18243215470a8604260a297a896a0767395a0727532438164709760a6977395769097607460762073207120))).map Grid.toRows)
private def box23791_2_gram5_run0 : Option (Grid 12) := box23791_2_gram5_run0Rows.map Grid.ofRows
private theorem box23791_2_gram5_run0_eq : (box23791_2_gram4_left.bind (run row23791Orientation.signs 26 0x3170731071a47453a18243215470a8604260a297a896a0767395a0727532438164709760a6977395769097607460762073207120)) = box23791_2_gram5_run0 := by decide +kernel

private theorem box23791_2_gram5_run : box23791_2_gram4_left.bind (run row23791Orientation.signs 26 0x3170731071a47453a18243215470a8604260a297a896a0767395a0727532438164709760a6977395769097607460762073207120) = box23791_2_gram5_run0 :=
  box23791_2_gram5_run0_eq

def box23791_2_gram5 : Tree 12 := .close 26 0x3170731071a47453a18243215470a8604260a297a896a0767395a0727532438164709760a6977395769097607460762073207120
private theorem box23791_2_gram5_checked : box23791_2_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box23791_2_gram5_run (by decide +kernel)

private def box23791_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram4_right.bind (run row23791Orientation.signs 12 0x7395753273957532b2877395876173519760746076207120))).map Grid.toRows)
private def box23791_2_gram6_run0 : Option (Grid 12) := box23791_2_gram6_run0Rows.map Grid.ofRows
private theorem box23791_2_gram6_run0_eq : (box23791_2_gram4_right.bind (run row23791Orientation.signs 12 0x7395753273957532b2877395876173519760746076207120)) = box23791_2_gram6_run0 := by decide +kernel

private theorem box23791_2_gram6_run : box23791_2_gram4_right.bind (run row23791Orientation.signs 12 0x7395753273957532b2877395876173519760746076207120) = box23791_2_gram6_run0 :=
  box23791_2_gram6_run0_eq

private def box23791_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram6_run0 0 0 1 2 (65041210940438) false).map Grid.toRows)
private def box23791_2_gram6_left : Option (Grid 12) := box23791_2_gram6_leftRows.map Grid.ofRows
private theorem box23791_2_gram6_left_eq : splitChild? row23791Orientation.signs box23791_2_gram6_run0 0 0 1 2 (65041210940438) false = box23791_2_gram6_left := by decide +kernel

private def box23791_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram6_run0 0 0 1 2 (65041210940438) true).map Grid.toRows)
private def box23791_2_gram6_right : Option (Grid 12) := box23791_2_gram6_rightRows.map Grid.ofRows
private theorem box23791_2_gram6_right_eq : splitChild? row23791Orientation.signs box23791_2_gram6_run0 0 0 1 2 (65041210940438) true = box23791_2_gram6_right := by decide +kernel

private def box23791_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram6_left.bind (run row23791Orientation.signs 17 0x7621716021607620761071b4b184b182605284328132826132515021712061204210))).map Grid.toRows)
private def box23791_2_gram7_run0 : Option (Grid 12) := box23791_2_gram7_run0Rows.map Grid.ofRows
private theorem box23791_2_gram7_run0_eq : (box23791_2_gram6_left.bind (run row23791Orientation.signs 17 0x7621716021607620761071b4b184b182605284328132826132515021712061204210)) = box23791_2_gram7_run0 := by decide +kernel

private theorem box23791_2_gram7_run : box23791_2_gram6_left.bind (run row23791Orientation.signs 17 0x7621716021607620761071b4b184b182605284328132826132515021712061204210) = box23791_2_gram7_run0 :=
  box23791_2_gram7_run0_eq

def box23791_2_gram7 : Tree 12 := .close 17 0x7621716021607620761071b4b184b182605284328132826132515021712061204210
private theorem box23791_2_gram7_checked : box23791_2_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box23791_2_gram7_run (by decide +kernel)

private def box23791_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram6_right.bind (run row23791Orientation.signs 18 0x217071b4b184b182843281328261746076206410b273b382615260528132826150213210))).map Grid.toRows)
private def box23791_2_gram8_run0 : Option (Grid 12) := box23791_2_gram8_run0Rows.map Grid.ofRows
private theorem box23791_2_gram8_run0_eq : (box23791_2_gram6_right.bind (run row23791Orientation.signs 18 0x217071b4b184b182843281328261746076206410b273b382615260528132826150213210)) = box23791_2_gram8_run0 := by decide +kernel

private theorem box23791_2_gram8_run : box23791_2_gram6_right.bind (run row23791Orientation.signs 18 0x217071b4b184b182843281328261746076206410b273b382615260528132826150213210) = box23791_2_gram8_run0 :=
  box23791_2_gram8_run0_eq

def box23791_2_gram8 : Tree 12 := .close 18 0x217071b4b184b182843281328261746076206410b273b382615260528132826150213210
private theorem box23791_2_gram8_checked : box23791_2_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box23791_2_gram8_run (by decide +kernel)

def box23791_2_gram6 : Tree 12 := .split 12 0x7395753273957532b2877395876173519760746076207120 1 2 (65041210940438) box23791_2_gram7 box23791_2_gram8
private theorem box23791_2_gram6_checked : box23791_2_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box23791_2_gram6_run box23791_2_gram6_left_eq box23791_2_gram6_right_eq box23791_2_gram7_checked box23791_2_gram8_checked

def box23791_2_gram4 : Tree 12 := .split 29 0x81328261806192836432813264818261923163528132826132109863216061526052532150212160635260525321502191607320612042103210 0 7 (93695587033148) box23791_2_gram5 box23791_2_gram6
private theorem box23791_2_gram4_checked : box23791_2_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box23791_2_gram4_run box23791_2_gram4_left_eq box23791_2_gram4_right_eq box23791_2_gram5_checked box23791_2_gram6_checked

private def box23791_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram3_right.bind (run row23791Orientation.signs 32 0x751071b4b184b182753284b18471745171b4b184b273b382b182743281324381428182614251502174808470547087207320712032107395b273b382615287327532843281328032826180614251547021303210b2877395975361526052873275328132548182615021213073203210739597536152853275328132213073203210))).map Grid.toRows)
private def box23791_2_gram9_run0 : Option (Grid 12) := box23791_2_gram9_run0Rows.map Grid.ofRows
private theorem box23791_2_gram9_run0_eq : (box23791_2_gram3_right.bind (run row23791Orientation.signs 32 0x751071b4b184b182753284b18471745171b4b184b273b382b182743281324381428182614251502174808470547087207320712032107395b273b382615287327532843281328032826180614251547021303210b2877395975361526052873275328132548182615021213073203210739597536152853275328132213073203210)) = box23791_2_gram9_run0 := by decide +kernel

private def box23791_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram9_run0.bind (run row23791Orientation.signs 32 0x751071b4b184b182753284b18471745171b4b184b273b382b182743281324381428182614251502174808470547087207320712032107395b273b382615287327532))).map Grid.toRows)
private def box23791_2_gram9_run32 : Option (Grid 12) := box23791_2_gram9_run32Rows.map Grid.ofRows
private theorem box23791_2_gram9_run32_eq : (box23791_2_gram9_run0.bind (run row23791Orientation.signs 32 0x751071b4b184b182753284b18471745171b4b184b273b382b182743281324381428182614251502174808470547087207320712032107395b273b382615287327532)) = box23791_2_gram9_run32 := by decide +kernel

private def box23791_2_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram9_run32.bind (run row23791Orientation.signs 1 0x7510))).map Grid.toRows)
private def box23791_2_gram9_run64 : Option (Grid 12) := box23791_2_gram9_run64Rows.map Grid.ofRows
private theorem box23791_2_gram9_run64_eq : (box23791_2_gram9_run32.bind (run row23791Orientation.signs 1 0x7510)) = box23791_2_gram9_run64 := by decide +kernel

private theorem box23791_2_gram9_run : box23791_2_gram3_right.bind (run row23791Orientation.signs 65 0x751071b4b184b182753284b18471745171b4b184b273b382b182743281324381428182614251502174808470547087207320712032107395b273b382615287327532843281328032826180614251547021303210b2877395975361526052873275328132548182615021213073203210739597536152853275328132213073203210) = box23791_2_gram9_run64 :=
  run_from_eq row23791Orientation.signs 32 33 0x751071b4b184b182753284b18471745171b4b184b273b382b182743281324381428182614251502174808470547087207320712032107395b273b382615287327532843281328032826180614251547021303210b2877395975361526052873275328132548182615021213073203210739597536152853275328132213073203210 box23791_2_gram9_run0_eq (run_from_eq row23791Orientation.signs 32 1 0x751071b4b184b182753284b18471745171b4b184b273b382b182743281324381428182614251502174808470547087207320712032107395b273b382615287327532 box23791_2_gram9_run32_eq (box23791_2_gram9_run64_eq))

def box23791_2_gram9 : Tree 12 := .close 65 0x751071b4b184b182753284b18471745171b4b184b273b382b182743281324381428182614251502174808470547087207320712032107395b273b382615287327532843281328032826180614251547021303210b2877395975361526052873275328132548182615021213073203210739597536152853275328132213073203210
private theorem box23791_2_gram9_checked : box23791_2_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box23791_2_gram9_run (by decide +kernel)

def box23791_2_gram3 : Tree 12 := .split 0 0x0 1 2 (78994580998040) box23791_2_gram4 box23791_2_gram9
private theorem box23791_2_gram3_checked : box23791_2_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_2_gram3_run box23791_2_gram3_left_eq box23791_2_gram3_right_eq box23791_2_gram4_checked box23791_2_gram9_checked

def box23791_2_gram1 : Tree 12 := .split 4 0x2130321021303210 0 7 (71455470492932) box23791_2_gram2 box23791_2_gram3
private theorem box23791_2_gram1_checked : box23791_2_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_2_gram1_run box23791_2_gram1_left_eq box23791_2_gram1_right_eq box23791_2_gram2_checked box23791_2_gram3_checked

private def box23791_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box23791_2_gram10_run0 : Option (Grid 12) := box23791_2_gram10_run0Rows.map Grid.ofRows
private theorem box23791_2_gram10_run0_eq : (box23791_2_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210)) = box23791_2_gram10_run0 := by decide +kernel

private theorem box23791_2_gram10_run : box23791_2_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210) = box23791_2_gram10_run0 :=
  box23791_2_gram10_run0_eq

private def box23791_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram10_run0 0 0 0 7 (160415947216338) false).map Grid.toRows)
private def box23791_2_gram10_left : Option (Grid 12) := box23791_2_gram10_leftRows.map Grid.ofRows
private theorem box23791_2_gram10_left_eq : splitChild? row23791Orientation.signs box23791_2_gram10_run0 0 0 0 7 (160415947216338) false = box23791_2_gram10_left := by decide +kernel

private def box23791_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram10_run0 0 0 0 7 (160415947216338) true).map Grid.toRows)
private def box23791_2_gram10_right : Option (Grid 12) := box23791_2_gram10_rightRows.map Grid.ofRows
private theorem box23791_2_gram10_right_eq : splitChild? row23791Orientation.signs box23791_2_gram10_run0 0 0 0 7 (160415947216338) true = box23791_2_gram10_right := by decide +kernel

private theorem box23791_2_gram11_run : box23791_2_gram10_left.bind (run row23791Orientation.signs 0 0x0) = box23791_2_gram10_left :=
  run_from_zero row23791Orientation.signs 0 box23791_2_gram10_left

private def box23791_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram10_left 0 0 1 2 (78994580998040) false).map Grid.toRows)
private def box23791_2_gram11_left : Option (Grid 12) := box23791_2_gram11_leftRows.map Grid.ofRows
private theorem box23791_2_gram11_left_eq : splitChild? row23791Orientation.signs box23791_2_gram10_left 0 0 1 2 (78994580998040) false = box23791_2_gram11_left := by decide +kernel

private def box23791_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram10_left 0 0 1 2 (78994580998040) true).map Grid.toRows)
private def box23791_2_gram11_right : Option (Grid 12) := box23791_2_gram11_rightRows.map Grid.ofRows
private theorem box23791_2_gram11_right_eq : splitChild? row23791Orientation.signs box23791_2_gram10_left 0 0 1 2 (78994580998040) true = box23791_2_gram11_right := by decide +kernel

private def box23791_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram11_left.bind (run row23791Orientation.signs 32 0xb382813264815481826185326432813282613210b287b1846352615281328261216032106152605281328261502121603210615260528132826150212160605284328132768150217120612042103210))).map Grid.toRows)
private def box23791_2_gram12_run0 : Option (Grid 12) := box23791_2_gram12_run0Rows.map Grid.ofRows
private theorem box23791_2_gram12_run0_eq : (box23791_2_gram11_left.bind (run row23791Orientation.signs 32 0xb382813264815481826185326432813282613210b287b1846352615281328261216032106152605281328261502121603210615260528132826150212160605284328132768150217120612042103210)) = box23791_2_gram12_run0 := by decide +kernel

private def box23791_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram12_run0.bind (run row23791Orientation.signs 8 0xb3828132648154818261853264328132))).map Grid.toRows)
private def box23791_2_gram12_run32 : Option (Grid 12) := box23791_2_gram12_run32Rows.map Grid.ofRows
private theorem box23791_2_gram12_run32_eq : (box23791_2_gram12_run0.bind (run row23791Orientation.signs 8 0xb3828132648154818261853264328132)) = box23791_2_gram12_run32 := by decide +kernel

private theorem box23791_2_gram12_run : box23791_2_gram11_left.bind (run row23791Orientation.signs 40 0xb382813264815481826185326432813282613210b287b1846352615281328261216032106152605281328261502121603210615260528132826150212160605284328132768150217120612042103210) = box23791_2_gram12_run32 :=
  run_from_eq row23791Orientation.signs 32 8 0xb382813264815481826185326432813282613210b287b1846352615281328261216032106152605281328261502121603210615260528132826150212160605284328132768150217120612042103210 box23791_2_gram12_run0_eq (box23791_2_gram12_run32_eq)

private def box23791_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram12_run32 0 0 0 7 (138175825394851) false).map Grid.toRows)
private def box23791_2_gram12_left : Option (Grid 12) := box23791_2_gram12_leftRows.map Grid.ofRows
private theorem box23791_2_gram12_left_eq : splitChild? row23791Orientation.signs box23791_2_gram12_run32 0 0 0 7 (138175825394851) false = box23791_2_gram12_left := by decide +kernel

private def box23791_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram12_run32 0 0 0 7 (138175825394851) true).map Grid.toRows)
private def box23791_2_gram12_right : Option (Grid 12) := box23791_2_gram12_rightRows.map Grid.ofRows
private theorem box23791_2_gram12_right_eq : splitChild? row23791Orientation.signs box23791_2_gram12_run32 0 0 0 7 (138175825394851) true = box23791_2_gram12_right := by decide +kernel

private def box23791_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram12_left.bind (run row23791Orientation.signs 32 0x721071b4b18484b2b182b2717451716042b771b4b184b273b382b18284b1b27176217321746071b4b184b18284b1762171b4b184b273b382b18284b1b273b382b182b273b382b28787327532876173517460762073207120))).map Grid.toRows)
private def box23791_2_gram13_run0 : Option (Grid 12) := box23791_2_gram13_run0Rows.map Grid.ofRows
private theorem box23791_2_gram13_run0_eq : (box23791_2_gram12_left.bind (run row23791Orientation.signs 32 0x721071b4b18484b2b182b2717451716042b771b4b184b273b382b18284b1b27176217321746071b4b184b18284b1762171b4b184b273b382b18284b1b273b382b182b273b382b28787327532876173517460762073207120)) = box23791_2_gram13_run0 := by decide +kernel

private def box23791_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram13_run0.bind (run row23791Orientation.signs 12 0x721071b4b18484b2b182b2717451716042b771b4b184b273))).map Grid.toRows)
private def box23791_2_gram13_run32 : Option (Grid 12) := box23791_2_gram13_run32Rows.map Grid.ofRows
private theorem box23791_2_gram13_run32_eq : (box23791_2_gram13_run0.bind (run row23791Orientation.signs 12 0x721071b4b18484b2b182b2717451716042b771b4b184b273)) = box23791_2_gram13_run32 := by decide +kernel

private theorem box23791_2_gram13_run : box23791_2_gram12_left.bind (run row23791Orientation.signs 44 0x721071b4b18484b2b182b2717451716042b771b4b184b273b382b18284b1b27176217321746071b4b184b18284b1762171b4b184b273b382b18284b1b273b382b182b273b382b28787327532876173517460762073207120) = box23791_2_gram13_run32 :=
  run_from_eq row23791Orientation.signs 32 12 0x721071b4b18484b2b182b2717451716042b771b4b184b273b382b18284b1b27176217321746071b4b184b18284b1762171b4b184b273b382b18284b1b273b382b182b273b382b28787327532876173517460762073207120 box23791_2_gram13_run0_eq (box23791_2_gram13_run32_eq)

def box23791_2_gram13 : Tree 12 := .close 44 0x721071b4b18484b2b182b2717451716042b771b4b184b273b382b18284b1b27176217321746071b4b184b18284b1762171b4b184b273b382b18284b1b273b382b182b273b382b28787327532876173517460762073207120
private theorem box23791_2_gram13_checked : box23791_2_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box23791_2_gram13_run (by decide +kernel)

private def box23791_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram12_right.bind (run row23791Orientation.signs 27 0x7610617571b4b18275327481b2718761762171b4b18484b2b18284b1746042b7b273b382b182b27173517160b2737621716076207320))).map Grid.toRows)
private def box23791_2_gram14_run0 : Option (Grid 12) := box23791_2_gram14_run0Rows.map Grid.ofRows
private theorem box23791_2_gram14_run0_eq : (box23791_2_gram12_right.bind (run row23791Orientation.signs 27 0x7610617571b4b18275327481b2718761762171b4b18484b2b18284b1746042b7b273b382b182b27173517160b2737621716076207320)) = box23791_2_gram14_run0 := by decide +kernel

private theorem box23791_2_gram14_run : box23791_2_gram12_right.bind (run row23791Orientation.signs 27 0x7610617571b4b18275327481b2718761762171b4b18484b2b18284b1746042b7b273b382b182b27173517160b2737621716076207320) = box23791_2_gram14_run0 :=
  box23791_2_gram14_run0_eq

def box23791_2_gram14 : Tree 12 := .close 27 0x7610617571b4b18275327481b2718761762171b4b18484b2b18284b1746042b7b273b382b182b27173517160b2737621716076207320
private theorem box23791_2_gram14_checked : box23791_2_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box23791_2_gram14_run (by decide +kernel)

def box23791_2_gram12 : Tree 12 := .split 40 0xb382813264815481826185326432813282613210b287b1846352615281328261216032106152605281328261502121603210615260528132826150212160605284328132768150217120612042103210 0 7 (138175825394851) box23791_2_gram13 box23791_2_gram14
private theorem box23791_2_gram12_checked : box23791_2_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box23791_2_gram12_run box23791_2_gram12_left_eq box23791_2_gram12_right_eq box23791_2_gram13_checked box23791_2_gram14_checked

private def box23791_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram11_right.bind (run row23791Orientation.signs 32 0x74a994a7948697a49863975384b273826352753287b164b1b68174816481428182619431532164909480748042b7b184b27387b284b243b2b382b1829162615284b1826180614251923121307120321042b79186b1849283b2739863b382b1826352813264815481826173219160213071203210b273b38261526052873285328132826173212130732071203210b28761528132803287215021213071203210))).map Grid.toRows)
private def box23791_2_gram15_run0 : Option (Grid 12) := box23791_2_gram15_run0Rows.map Grid.ofRows
private theorem box23791_2_gram15_run0_eq : (box23791_2_gram11_right.bind (run row23791Orientation.signs 32 0x74a994a7948697a49863975384b273826352753287b164b1b68174816481428182619431532164909480748042b7b184b27387b284b243b2b382b1829162615284b1826180614251923121307120321042b79186b1849283b2739863b382b1826352813264815481826173219160213071203210b273b38261526052873285328132826173212130732071203210b28761528132803287215021213071203210)) = box23791_2_gram15_run0 := by decide +kernel

private def box23791_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram15_run0.bind (run row23791Orientation.signs 32 0x74a994a7948697a49863975384b273826352753287b164b1b68174816481428182619431532164909480748042b7b184b27387b284b243b2b382b1829162615284b1826180614251923121307120321042b79186b1849283b2739863b382b182))).map Grid.toRows)
private def box23791_2_gram15_run32 : Option (Grid 12) := box23791_2_gram15_run32Rows.map Grid.ofRows
private theorem box23791_2_gram15_run32_eq : (box23791_2_gram15_run0.bind (run row23791Orientation.signs 32 0x74a994a7948697a49863975384b273826352753287b164b1b68174816481428182619431532164909480748042b7b184b27387b284b243b2b382b1829162615284b1826180614251923121307120321042b79186b1849283b2739863b382b182)) = box23791_2_gram15_run32 := by decide +kernel

private def box23791_2_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram15_run32.bind (run row23791Orientation.signs 16 0x74a994a7948697a49863975384b273826352753287b164b1b681748164814281))).map Grid.toRows)
private def box23791_2_gram15_run64 : Option (Grid 12) := box23791_2_gram15_run64Rows.map Grid.ofRows
private theorem box23791_2_gram15_run64_eq : (box23791_2_gram15_run32.bind (run row23791Orientation.signs 16 0x74a994a7948697a49863975384b273826352753287b164b1b681748164814281)) = box23791_2_gram15_run64 := by decide +kernel

private theorem box23791_2_gram15_run : box23791_2_gram11_right.bind (run row23791Orientation.signs 80 0x74a994a7948697a49863975384b273826352753287b164b1b68174816481428182619431532164909480748042b7b184b27387b284b243b2b382b1829162615284b1826180614251923121307120321042b79186b1849283b2739863b382b1826352813264815481826173219160213071203210b273b38261526052873285328132826173212130732071203210b28761528132803287215021213071203210) = box23791_2_gram15_run64 :=
  run_from_eq row23791Orientation.signs 32 48 0x74a994a7948697a49863975384b273826352753287b164b1b68174816481428182619431532164909480748042b7b184b27387b284b243b2b382b1829162615284b1826180614251923121307120321042b79186b1849283b2739863b382b1826352813264815481826173219160213071203210b273b38261526052873285328132826173212130732071203210b28761528132803287215021213071203210 box23791_2_gram15_run0_eq (run_from_eq row23791Orientation.signs 32 16 0x74a994a7948697a49863975384b273826352753287b164b1b68174816481428182619431532164909480748042b7b184b27387b284b243b2b382b1829162615284b1826180614251923121307120321042b79186b1849283b2739863b382b182 box23791_2_gram15_run32_eq (box23791_2_gram15_run64_eq))

def box23791_2_gram15 : Tree 12 := .close 80 0x74a994a7948697a49863975384b273826352753287b164b1b68174816481428182619431532164909480748042b7b184b27387b284b243b2b382b1829162615284b1826180614251923121307120321042b79186b1849283b2739863b382b1826352813264815481826173219160213071203210b273b38261526052873285328132826173212130732071203210b28761528132803287215021213071203210
private theorem box23791_2_gram15_checked : box23791_2_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_2_gram15_run (by decide +kernel)

def box23791_2_gram11 : Tree 12 := .split 0 0x0 1 2 (78994580998040) box23791_2_gram12 box23791_2_gram15
private theorem box23791_2_gram11_checked : box23791_2_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box23791_2_gram11_run box23791_2_gram11_left_eq box23791_2_gram11_right_eq box23791_2_gram12_checked box23791_2_gram15_checked

private theorem box23791_2_gram16_run : box23791_2_gram10_right.bind (run row23791Orientation.signs 0 0x0) = box23791_2_gram10_right :=
  run_from_zero row23791Orientation.signs 0 box23791_2_gram10_right

private def box23791_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram10_right 0 0 1 2 (78994580998040) false).map Grid.toRows)
private def box23791_2_gram16_left : Option (Grid 12) := box23791_2_gram16_leftRows.map Grid.ofRows
private theorem box23791_2_gram16_left_eq : splitChild? row23791Orientation.signs box23791_2_gram10_right 0 0 1 2 (78994580998040) false = box23791_2_gram16_left := by decide +kernel

private def box23791_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram10_right 0 0 1 2 (78994580998040) true).map Grid.toRows)
private def box23791_2_gram16_right : Option (Grid 12) := box23791_2_gram16_rightRows.map Grid.ofRows
private theorem box23791_2_gram16_right_eq : splitChild? row23791Orientation.signs box23791_2_gram10_right 0 0 1 2 (78994580998040) true = box23791_2_gram16_right := by decide +kernel

private def box23791_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram16_left.bind (run row23791Orientation.signs 32 0x42b7b184b18284b1b271b184b18284b1b271b184b182813284b1b271826180617160b184b1828132803284b1b2718261b18261528132b27182617621716032102160b287b184615260528432813287618261762150217160216060528132762150217120612042103210))).map Grid.toRows)
private def box23791_2_gram17_run0 : Option (Grid 12) := box23791_2_gram17_run0Rows.map Grid.ofRows
private theorem box23791_2_gram17_run0_eq : (box23791_2_gram16_left.bind (run row23791Orientation.signs 32 0x42b7b184b18284b1b271b184b18284b1b271b184b182813284b1b271826180617160b184b1828132803284b1b2718261b18261528132b27182617621716032102160b287b184615260528432813287618261762150217160216060528132762150217120612042103210)) = box23791_2_gram17_run0 := by decide +kernel

private def box23791_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram17_run0.bind (run row23791Orientation.signs 21 0x42b7b184b18284b1b271b184b18284b1b271b184b182813284b1b271826180617160b184b18281328032))).map Grid.toRows)
private def box23791_2_gram17_run32 : Option (Grid 12) := box23791_2_gram17_run32Rows.map Grid.ofRows
private theorem box23791_2_gram17_run32_eq : (box23791_2_gram17_run0.bind (run row23791Orientation.signs 21 0x42b7b184b18284b1b271b184b18284b1b271b184b182813284b1b271826180617160b184b18281328032)) = box23791_2_gram17_run32 := by decide +kernel

private theorem box23791_2_gram17_run : box23791_2_gram16_left.bind (run row23791Orientation.signs 53 0x42b7b184b18284b1b271b184b18284b1b271b184b182813284b1b271826180617160b184b1828132803284b1b2718261b18261528132b27182617621716032102160b287b184615260528432813287618261762150217160216060528132762150217120612042103210) = box23791_2_gram17_run32 :=
  run_from_eq row23791Orientation.signs 32 21 0x42b7b184b18284b1b271b184b18284b1b271b184b182813284b1b271826180617160b184b1828132803284b1b2718261b18261528132b27182617621716032102160b287b184615260528432813287618261762150217160216060528132762150217120612042103210 box23791_2_gram17_run0_eq (box23791_2_gram17_run32_eq)

private def box23791_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram17_run32 0 0 0 7 (182656069037825) false).map Grid.toRows)
private def box23791_2_gram17_left : Option (Grid 12) := box23791_2_gram17_leftRows.map Grid.ofRows
private theorem box23791_2_gram17_left_eq : splitChild? row23791Orientation.signs box23791_2_gram17_run32 0 0 0 7 (182656069037825) false = box23791_2_gram17_left := by decide +kernel

private def box23791_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_2_gram17_run32 0 0 0 7 (182656069037825) true).map Grid.toRows)
private def box23791_2_gram17_right : Option (Grid 12) := box23791_2_gram17_rightRows.map Grid.ofRows
private theorem box23791_2_gram17_right_eq : splitChild? row23791Orientation.signs box23791_2_gram17_run32 0 0 0 7 (182656069037825) true = box23791_2_gram17_right := by decide +kernel

private def box23791_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram17_left.bind (run row23791Orientation.signs 26 0xb382b372b281b2717321716071b4b18484b27382b18287b17481b2814281b2717621746042b7b18487b284b2b18284b1b2717160))).map Grid.toRows)
private def box23791_2_gram18_run0 : Option (Grid 12) := box23791_2_gram18_run0Rows.map Grid.ofRows
private theorem box23791_2_gram18_run0_eq : (box23791_2_gram17_left.bind (run row23791Orientation.signs 26 0xb382b372b281b2717321716071b4b18484b27382b18287b17481b2814281b2717621746042b7b18487b284b2b18284b1b2717160)) = box23791_2_gram18_run0 := by decide +kernel

private theorem box23791_2_gram18_run : box23791_2_gram17_left.bind (run row23791Orientation.signs 26 0xb382b372b281b2717321716071b4b18484b27382b18287b17481b2814281b2717621746042b7b18487b284b2b18284b1b2717160) = box23791_2_gram18_run0 :=
  box23791_2_gram18_run0_eq

def box23791_2_gram18 : Tree 12 := .close 26 0xb382b372b281b2717321716071b4b18484b27382b18287b17481b2814281b2717621746042b7b18487b284b2b18284b1b2717160
private theorem box23791_2_gram18_checked : box23791_2_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box23791_2_gram18_run (by decide +kernel)

private def box23791_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram17_right.bind (run row23791Orientation.signs 23 0xb287b28387b2b372b281b2718721732173b0716082b7b087b18487b2b382b182b07284b1b2718761b06176217160))).map Grid.toRows)
private def box23791_2_gram19_run0 : Option (Grid 12) := box23791_2_gram19_run0Rows.map Grid.ofRows
private theorem box23791_2_gram19_run0_eq : (box23791_2_gram17_right.bind (run row23791Orientation.signs 23 0xb287b28387b2b372b281b2718721732173b0716082b7b087b18487b2b382b182b07284b1b2718761b06176217160)) = box23791_2_gram19_run0 := by decide +kernel

private theorem box23791_2_gram19_run : box23791_2_gram17_right.bind (run row23791Orientation.signs 23 0xb287b28387b2b372b281b2718721732173b0716082b7b087b18487b2b382b182b07284b1b2718761b06176217160) = box23791_2_gram19_run0 :=
  box23791_2_gram19_run0_eq

def box23791_2_gram19 : Tree 12 := .close 23 0xb287b28387b2b372b281b2718721732173b0716082b7b087b18487b2b382b182b07284b1b2718761b06176217160
private theorem box23791_2_gram19_checked : box23791_2_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box23791_2_gram19_run (by decide +kernel)

def box23791_2_gram17 : Tree 12 := .split 53 0x42b7b184b18284b1b271b184b18284b1b271b184b182813284b1b271826180617160b184b1828132803284b1b2718261b18261528132b27182617621716032102160b287b184615260528432813287618261762150217160216060528132762150217120612042103210 0 7 (182656069037825) box23791_2_gram18 box23791_2_gram19
private theorem box23791_2_gram17_checked : box23791_2_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box23791_2_gram17_run box23791_2_gram17_left_eq box23791_2_gram17_right_eq box23791_2_gram18_checked box23791_2_gram19_checked

private def box23791_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram16_right.bind (run row23791Orientation.signs 32 0xb372b28182613210b164b273b38273826152813264b1b6816481649094802130b184b273986387b284b2b382b182635260528132803284b16481826142517321321042b7b184b273b382b182813254818261b273b38261528532843282614251732150215490213071203210b2876152873281328721732150212130732071203210))).map Grid.toRows)
private def box23791_2_gram20_run0 : Option (Grid 12) := box23791_2_gram20_run0Rows.map Grid.ofRows
private theorem box23791_2_gram20_run0_eq : (box23791_2_gram16_right.bind (run row23791Orientation.signs 32 0xb372b28182613210b164b273b38273826152813264b1b6816481649094802130b184b273986387b284b2b382b182635260528132803284b16481826142517321321042b7b184b273b382b182813254818261b273b38261528532843282614251732150215490213071203210b2876152873281328721732150212130732071203210)) = box23791_2_gram20_run0 := by decide +kernel

private def box23791_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram20_run0.bind (run row23791Orientation.signs 32 0xb372b28182613210b164b273b38273826152813264b1b6816481649094802130b184b273986387b284b2b382b182635260528132803284b164818261425173213210))).map Grid.toRows)
private def box23791_2_gram20_run32 : Option (Grid 12) := box23791_2_gram20_run32Rows.map Grid.ofRows
private theorem box23791_2_gram20_run32_eq : (box23791_2_gram20_run0.bind (run row23791Orientation.signs 32 0xb372b28182613210b164b273b38273826152813264b1b6816481649094802130b184b273986387b284b2b382b182635260528132803284b164818261425173213210)) = box23791_2_gram20_run32 := by decide +kernel

private def box23791_2_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_2_gram20_run32.bind (run row23791Orientation.signs 1 0xb372))).map Grid.toRows)
private def box23791_2_gram20_run64 : Option (Grid 12) := box23791_2_gram20_run64Rows.map Grid.ofRows
private theorem box23791_2_gram20_run64_eq : (box23791_2_gram20_run32.bind (run row23791Orientation.signs 1 0xb372)) = box23791_2_gram20_run64 := by decide +kernel

private theorem box23791_2_gram20_run : box23791_2_gram16_right.bind (run row23791Orientation.signs 65 0xb372b28182613210b164b273b38273826152813264b1b6816481649094802130b184b273986387b284b2b382b182635260528132803284b16481826142517321321042b7b184b273b382b182813254818261b273b38261528532843282614251732150215490213071203210b2876152873281328721732150212130732071203210) = box23791_2_gram20_run64 :=
  run_from_eq row23791Orientation.signs 32 33 0xb372b28182613210b164b273b38273826152813264b1b6816481649094802130b184b273986387b284b2b382b182635260528132803284b16481826142517321321042b7b184b273b382b182813254818261b273b38261528532843282614251732150215490213071203210b2876152873281328721732150212130732071203210 box23791_2_gram20_run0_eq (run_from_eq row23791Orientation.signs 32 1 0xb372b28182613210b164b273b38273826152813264b1b6816481649094802130b184b273986387b284b2b382b182635260528132803284b164818261425173213210 box23791_2_gram20_run32_eq (box23791_2_gram20_run64_eq))

def box23791_2_gram20 : Tree 12 := .close 65 0xb372b28182613210b164b273b38273826152813264b1b6816481649094802130b184b273986387b284b2b382b182635260528132803284b16481826142517321321042b7b184b273b382b182813254818261b273b38261528532843282614251732150215490213071203210b2876152873281328721732150212130732071203210
private theorem box23791_2_gram20_checked : box23791_2_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box23791_2_gram20_run (by decide +kernel)

def box23791_2_gram16 : Tree 12 := .split 0 0x0 1 2 (78994580998040) box23791_2_gram17 box23791_2_gram20
private theorem box23791_2_gram16_checked : box23791_2_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box23791_2_gram16_run box23791_2_gram16_left_eq box23791_2_gram16_right_eq box23791_2_gram17_checked box23791_2_gram20_checked

def box23791_2_gram10 : Tree 12 := .split 4 0x2130321021303210 0 7 (160415947216338) box23791_2_gram11 box23791_2_gram16
private theorem box23791_2_gram10_checked : box23791_2_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_2_gram10_run box23791_2_gram10_left_eq box23791_2_gram10_right_eq box23791_2_gram11_checked box23791_2_gram16_checked

def box23791_2_gram0 : Tree 12 := .split 2 0x21602130 0 7 (115935703573365) box23791_2_gram1 box23791_2_gram10
private theorem box23791_2_gram0_checked : box23791_2_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_2_start = true :=
  Tree.checkToFrom_split_eq box23791_2_gram0_run box23791_2_gram0_left_eq box23791_2_gram0_right_eq box23791_2_gram1_checked box23791_2_gram10_checked

def box23791_2 : CoherenceTree 12 := .box box23791_2_gram0

theorem box23791_2_checked : box23791_2.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box23791_2_gram0)
    box23791_2_start_eq box23791_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
