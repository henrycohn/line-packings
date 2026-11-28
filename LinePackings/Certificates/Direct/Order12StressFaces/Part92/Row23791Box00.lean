module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23791_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box23791_0_start : Option (Grid 12) := box23791_0_startRows.map Grid.ofRows
private theorem box23791_0_start_eq : (some (angleStart row23791Pattern row23791Cuts (203787883138514, 204157319045446))) = box23791_0_start := by decide +kernel

private theorem box23791_0_gram0_run : box23791_0_start.bind (run row23791Orientation.signs 0 0x0) = box23791_0_start :=
  run_from_zero row23791Orientation.signs 0 box23791_0_start

private def box23791_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_start 0 0 0 7 (116074065593325) false).map Grid.toRows)
private def box23791_0_gram0_left : Option (Grid 12) := box23791_0_gram0_leftRows.map Grid.ofRows
private theorem box23791_0_gram0_left_eq : splitChild? row23791Orientation.signs box23791_0_start 0 0 0 7 (116074065593325) false = box23791_0_gram0_left := by decide +kernel

private def box23791_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_start 0 0 0 7 (116074065593325) true).map Grid.toRows)
private def box23791_0_gram0_right : Option (Grid 12) := box23791_0_gram0_rightRows.map Grid.ofRows
private theorem box23791_0_gram0_right_eq : splitChild? row23791Orientation.signs box23791_0_start 0 0 0 7 (116074065593325) true = box23791_0_gram0_right := by decide +kernel

private def box23791_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram0_left.bind (run row23791Orientation.signs 5 0x21303210216021303210))).map Grid.toRows)
private def box23791_0_gram1_run0 : Option (Grid 12) := box23791_0_gram1_run0Rows.map Grid.ofRows
private theorem box23791_0_gram1_run0_eq : (box23791_0_gram0_left.bind (run row23791Orientation.signs 5 0x21303210216021303210)) = box23791_0_gram1_run0 := by decide +kernel

private theorem box23791_0_gram1_run : box23791_0_gram0_left.bind (run row23791Orientation.signs 5 0x21303210216021303210) = box23791_0_gram1_run0 :=
  box23791_0_gram1_run0_eq

private def box23791_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram1_run0 0 0 0 7 (72415037060851) false).map Grid.toRows)
private def box23791_0_gram1_left : Option (Grid 12) := box23791_0_gram1_leftRows.map Grid.ofRows
private theorem box23791_0_gram1_left_eq : splitChild? row23791Orientation.signs box23791_0_gram1_run0 0 0 0 7 (72415037060851) false = box23791_0_gram1_left := by decide +kernel

private def box23791_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram1_run0 0 0 0 7 (72415037060851) true).map Grid.toRows)
private def box23791_0_gram1_right : Option (Grid 12) := box23791_0_gram1_rightRows.map Grid.ofRows
private theorem box23791_0_gram1_right_eq : splitChild? row23791Orientation.signs box23791_0_gram1_run0 0 0 0 7 (72415037060851) true = box23791_0_gram1_right := by decide +kernel

private def box23791_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram1_left.bind (run row23791Orientation.signs 8 0x70627690976076207095768197507120))).map Grid.toRows)
private def box23791_0_gram2_run0 : Option (Grid 12) := box23791_0_gram2_run0Rows.map Grid.ofRows
private theorem box23791_0_gram2_run0_eq : (box23791_0_gram1_left.bind (run row23791Orientation.signs 8 0x70627690976076207095768197507120)) = box23791_0_gram2_run0 := by decide +kernel

private theorem box23791_0_gram2_run : box23791_0_gram1_left.bind (run row23791Orientation.signs 8 0x70627690976076207095768197507120) = box23791_0_gram2_run0 :=
  box23791_0_gram2_run0_eq

def box23791_0_gram2 : Tree 12 := .close 8 0x70627690976076207095768197507120
private theorem box23791_0_gram2_checked : box23791_0_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box23791_0_gram2_run (by decide +kernel)

private theorem box23791_0_gram3_run : box23791_0_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_0_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_0_gram1_right

private def box23791_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram1_right 0 0 1 2 (77416948806765) false).map Grid.toRows)
private def box23791_0_gram3_left : Option (Grid 12) := box23791_0_gram3_leftRows.map Grid.ofRows
private theorem box23791_0_gram3_left_eq : splitChild? row23791Orientation.signs box23791_0_gram1_right 0 0 1 2 (77416948806765) false = box23791_0_gram3_left := by decide +kernel

private def box23791_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram1_right 0 0 1 2 (77416948806765) true).map Grid.toRows)
private def box23791_0_gram3_right : Option (Grid 12) := box23791_0_gram3_rightRows.map Grid.ofRows
private theorem box23791_0_gram3_right_eq : splitChild? row23791Orientation.signs box23791_0_gram1_right 0 0 1 2 (77416948806765) true = box23791_0_gram3_right := by decide +kernel

private def box23791_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram3_left.bind (run row23791Orientation.signs 32 0x71b4b182745154314321748042b771b4b273b382b18284b174807460b273b382b18287326432803284b164814381b2818761826180617620b184b273b382b182635284b1b184b273b382b18281328261b287739560528732753284328132876182617320712032107395615275328132826153215021976021607620739597536052813250217320612042103210))).map Grid.toRows)
private def box23791_0_gram4_run0 : Option (Grid 12) := box23791_0_gram4_run0Rows.map Grid.ofRows
private theorem box23791_0_gram4_run0_eq : (box23791_0_gram3_left.bind (run row23791Orientation.signs 32 0x71b4b182745154314321748042b771b4b273b382b18284b174807460b273b382b18287326432803284b164814381b2818761826180617620b184b273b382b182635284b1b184b273b382b18281328261b287739560528732753284328132876182617320712032107395615275328132826153215021976021607620739597536052813250217320612042103210)) = box23791_0_gram4_run0 := by decide +kernel

private def box23791_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram4_run0.bind (run row23791Orientation.signs 32 0x71b4b182745154314321748042b771b4b273b382b18284b174807460b273b382b18287326432803284b164814381b2818761826180617620b184b273b382b182635284b1b184b273b382b1828132))).map Grid.toRows)
private def box23791_0_gram4_run32 : Option (Grid 12) := box23791_0_gram4_run32Rows.map Grid.ofRows
private theorem box23791_0_gram4_run32_eq : (box23791_0_gram4_run0.bind (run row23791Orientation.signs 32 0x71b4b182745154314321748042b771b4b273b382b18284b174807460b273b382b18287326432803284b164814381b2818761826180617620b184b273b382b182635284b1b184b273b382b1828132)) = box23791_0_gram4_run32 := by decide +kernel

private def box23791_0_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram4_run32.bind (run row23791Orientation.signs 7 0x71b4b182745154314321748042b7))).map Grid.toRows)
private def box23791_0_gram4_run64 : Option (Grid 12) := box23791_0_gram4_run64Rows.map Grid.ofRows
private theorem box23791_0_gram4_run64_eq : (box23791_0_gram4_run32.bind (run row23791Orientation.signs 7 0x71b4b182745154314321748042b7)) = box23791_0_gram4_run64 := by decide +kernel

private theorem box23791_0_gram4_run : box23791_0_gram3_left.bind (run row23791Orientation.signs 71 0x71b4b182745154314321748042b771b4b273b382b18284b174807460b273b382b18287326432803284b164814381b2818761826180617620b184b273b382b182635284b1b184b273b382b18281328261b287739560528732753284328132876182617320712032107395615275328132826153215021976021607620739597536052813250217320612042103210) = box23791_0_gram4_run64 :=
  run_from_eq row23791Orientation.signs 32 39 0x71b4b182745154314321748042b771b4b273b382b18284b174807460b273b382b18287326432803284b164814381b2818761826180617620b184b273b382b182635284b1b184b273b382b18281328261b287739560528732753284328132876182617320712032107395615275328132826153215021976021607620739597536052813250217320612042103210 box23791_0_gram4_run0_eq (run_from_eq row23791Orientation.signs 32 7 0x71b4b182745154314321748042b771b4b273b382b18284b174807460b273b382b18287326432803284b164814381b2818761826180617620b184b273b382b182635284b1b184b273b382b1828132 box23791_0_gram4_run32_eq (box23791_0_gram4_run64_eq))

def box23791_0_gram4 : Tree 12 := .close 71 0x71b4b182745154314321748042b771b4b273b382b18284b174807460b273b382b18287326432803284b164814381b2818761826180617620b184b273b382b182635284b1b184b273b382b18281328261b287739560528732753284328132876182617320712032107395615275328132826153215021976021607620739597536052813250217320612042103210
private theorem box23791_0_gram4_checked : box23791_0_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box23791_0_gram4_run (by decide +kernel)

private def box23791_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram3_right.bind (run row23791Orientation.signs 32 0x71b4b1827451745071b4b184b273b382b182826154707450b273b3826152753281328261502154902130732071203210b2877395975361528732753281325021213073203210))).map Grid.toRows)
private def box23791_0_gram5_run0 : Option (Grid 12) := box23791_0_gram5_run0Rows.map Grid.ofRows
private theorem box23791_0_gram5_run0_eq : (box23791_0_gram3_right.bind (run row23791Orientation.signs 32 0x71b4b1827451745071b4b184b273b382b182826154707450b273b3826152753281328261502154902130732071203210b2877395975361528732753281325021213073203210)) = box23791_0_gram5_run0 := by decide +kernel

private def box23791_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram5_run0.bind (run row23791Orientation.signs 3 0x71b4b1827451))).map Grid.toRows)
private def box23791_0_gram5_run32 : Option (Grid 12) := box23791_0_gram5_run32Rows.map Grid.ofRows
private theorem box23791_0_gram5_run32_eq : (box23791_0_gram5_run0.bind (run row23791Orientation.signs 3 0x71b4b1827451)) = box23791_0_gram5_run32 := by decide +kernel

private theorem box23791_0_gram5_run : box23791_0_gram3_right.bind (run row23791Orientation.signs 35 0x71b4b1827451745071b4b184b273b382b182826154707450b273b3826152753281328261502154902130732071203210b2877395975361528732753281325021213073203210) = box23791_0_gram5_run32 :=
  run_from_eq row23791Orientation.signs 32 3 0x71b4b1827451745071b4b184b273b382b182826154707450b273b3826152753281328261502154902130732071203210b2877395975361528732753281325021213073203210 box23791_0_gram5_run0_eq (box23791_0_gram5_run32_eq)

def box23791_0_gram5 : Tree 12 := .close 35 0x71b4b1827451745071b4b184b273b382b182826154707450b273b3826152753281328261502154902130732071203210b2877395975361528732753281325021213073203210
private theorem box23791_0_gram5_checked : box23791_0_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box23791_0_gram5_run (by decide +kernel)

def box23791_0_gram3 : Tree 12 := .split 0 0x0 1 2 (77416948806765) box23791_0_gram4 box23791_0_gram5
private theorem box23791_0_gram3_checked : box23791_0_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_0_gram3_run box23791_0_gram3_left_eq box23791_0_gram3_right_eq box23791_0_gram4_checked box23791_0_gram5_checked

def box23791_0_gram1 : Tree 12 := .split 5 0x21303210216021303210 0 7 (72415037060851) box23791_0_gram2 box23791_0_gram3
private theorem box23791_0_gram1_checked : box23791_0_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_0_gram1_run box23791_0_gram1_left_eq box23791_0_gram1_right_eq box23791_0_gram2_checked box23791_0_gram3_checked

private def box23791_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram0_right.bind (run row23791Orientation.signs 5 0x21303210216021303210))).map Grid.toRows)
private def box23791_0_gram6_run0 : Option (Grid 12) := box23791_0_gram6_run0Rows.map Grid.ofRows
private theorem box23791_0_gram6_run0_eq : (box23791_0_gram0_right.bind (run row23791Orientation.signs 5 0x21303210216021303210)) = box23791_0_gram6_run0 := by decide +kernel

private theorem box23791_0_gram6_run : box23791_0_gram0_right.bind (run row23791Orientation.signs 5 0x21303210216021303210) = box23791_0_gram6_run0 :=
  box23791_0_gram6_run0_eq

private def box23791_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram6_run0 0 0 0 7 (160115692319385) false).map Grid.toRows)
private def box23791_0_gram6_left : Option (Grid 12) := box23791_0_gram6_leftRows.map Grid.ofRows
private theorem box23791_0_gram6_left_eq : splitChild? row23791Orientation.signs box23791_0_gram6_run0 0 0 0 7 (160115692319385) false = box23791_0_gram6_left := by decide +kernel

private def box23791_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram6_run0 0 0 0 7 (160115692319385) true).map Grid.toRows)
private def box23791_0_gram6_right : Option (Grid 12) := box23791_0_gram6_rightRows.map Grid.ofRows
private theorem box23791_0_gram6_right_eq : splitChild? row23791Orientation.signs box23791_0_gram6_run0 0 0 0 7 (160115692319385) true = box23791_0_gram6_right := by decide +kernel

private theorem box23791_0_gram7_run : box23791_0_gram6_left.bind (run row23791Orientation.signs 0 0x0) = box23791_0_gram6_left :=
  run_from_zero row23791Orientation.signs 0 box23791_0_gram6_left

private def box23791_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram6_left 0 0 1 2 (77416948806765) false).map Grid.toRows)
private def box23791_0_gram7_left : Option (Grid 12) := box23791_0_gram7_leftRows.map Grid.ofRows
private theorem box23791_0_gram7_left_eq : splitChild? row23791Orientation.signs box23791_0_gram6_left 0 0 1 2 (77416948806765) false = box23791_0_gram7_left := by decide +kernel

private def box23791_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram6_left 0 0 1 2 (77416948806765) true).map Grid.toRows)
private def box23791_0_gram7_right : Option (Grid 12) := box23791_0_gram7_rightRows.map Grid.ofRows
private theorem box23791_0_gram7_right_eq : splitChild? row23791Orientation.signs box23791_0_gram6_left 0 0 1 2 (77416948806765) true = box23791_0_gram7_right := by decide +kernel

private def box23791_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram7_left.bind (run row23791Orientation.signs 32 0x84b1b281b184b382b18284b1b287b184b18284b1438182618721b287b184b182813284b1648182618721b287b1826432813287618261872171603210b287b184635261528132826121607620712032106152605281328261502121606052813276818761826150217120612042103210))).map Grid.toRows)
private def box23791_0_gram8_run0 : Option (Grid 12) := box23791_0_gram8_run0Rows.map Grid.ofRows
private theorem box23791_0_gram8_run0_eq : (box23791_0_gram7_left.bind (run row23791Orientation.signs 32 0x84b1b281b184b382b18284b1b287b184b18284b1438182618721b287b184b182813284b1648182618721b287b1826432813287618261872171603210b287b184635261528132826121607620712032106152605281328261502121606052813276818761826150217120612042103210)) = box23791_0_gram8_run0 := by decide +kernel

private def box23791_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram8_run0.bind (run row23791Orientation.signs 24 0x84b1b281b184b382b18284b1b287b184b18284b1438182618721b287b184b182813284b1648182618721b287b1826432))).map Grid.toRows)
private def box23791_0_gram8_run32 : Option (Grid 12) := box23791_0_gram8_run32Rows.map Grid.ofRows
private theorem box23791_0_gram8_run32_eq : (box23791_0_gram8_run0.bind (run row23791Orientation.signs 24 0x84b1b281b184b382b18284b1b287b184b18284b1438182618721b287b184b182813284b1648182618721b287b1826432)) = box23791_0_gram8_run32 := by decide +kernel

private theorem box23791_0_gram8_run : box23791_0_gram7_left.bind (run row23791Orientation.signs 56 0x84b1b281b184b382b18284b1b287b184b18284b1438182618721b287b184b182813284b1648182618721b287b1826432813287618261872171603210b287b184635261528132826121607620712032106152605281328261502121606052813276818761826150217120612042103210) = box23791_0_gram8_run32 :=
  run_from_eq row23791Orientation.signs 32 24 0x84b1b281b184b382b18284b1b287b184b18284b1438182618721b287b184b182813284b1648182618721b287b1826432813287618261872171603210b287b184635261528132826121607620712032106152605281328261502121606052813276818761826150217120612042103210 box23791_0_gram8_run0_eq (box23791_0_gram8_run32_eq)

private def box23791_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram8_run32 0 0 0 7 (138094878956355) false).map Grid.toRows)
private def box23791_0_gram8_left : Option (Grid 12) := box23791_0_gram8_leftRows.map Grid.ofRows
private theorem box23791_0_gram8_left_eq : splitChild? row23791Orientation.signs box23791_0_gram8_run32 0 0 0 7 (138094878956355) false = box23791_0_gram8_left := by decide +kernel

private def box23791_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram8_run32 0 0 0 7 (138094878956355) true).map Grid.toRows)
private def box23791_0_gram8_right : Option (Grid 12) := box23791_0_gram8_rightRows.map Grid.ofRows
private theorem box23791_0_gram8_right_eq : splitChild? row23791Orientation.signs box23791_0_gram8_run32 0 0 0 7 (138094878956355) true = box23791_0_gram8_right := by decide +kernel

private def box23791_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram8_left.bind (run row23791Orientation.signs 29 0xb273b243b382738287b1b281b27187217321432142b771b4b184b273b382b182745154318421432142b771b4b273753273517460762073207120))).map Grid.toRows)
private def box23791_0_gram9_run0 : Option (Grid 12) := box23791_0_gram9_run0Rows.map Grid.ofRows
private theorem box23791_0_gram9_run0_eq : (box23791_0_gram8_left.bind (run row23791Orientation.signs 29 0xb273b243b382738287b1b281b27187217321432142b771b4b184b273b382b182745154318421432142b771b4b273753273517460762073207120)) = box23791_0_gram9_run0 := by decide +kernel

private theorem box23791_0_gram9_run : box23791_0_gram8_left.bind (run row23791Orientation.signs 29 0xb273b243b382738287b1b281b27187217321432142b771b4b184b273b382b182745154318421432142b771b4b273753273517460762073207120) = box23791_0_gram9_run0 :=
  box23791_0_gram9_run0_eq

def box23791_0_gram9 : Tree 12 := .close 29 0xb273b243b382738287b1b281b27187217321432142b771b4b184b273b382b182745154318421432142b771b4b273753273517460762073207120
private theorem box23791_0_gram9_checked : box23791_0_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box23791_0_gram9_run (by decide +kernel)

private def box23791_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram8_right.bind (run row23791Orientation.signs 23 0xb073b04343b2b3827382b34287b1b2717321432142b771b4b27387b2b382b182b072b27173517460716076207320))).map Grid.toRows)
private def box23791_0_gram10_run0 : Option (Grid 12) := box23791_0_gram10_run0Rows.map Grid.ofRows
private theorem box23791_0_gram10_run0_eq : (box23791_0_gram8_right.bind (run row23791Orientation.signs 23 0xb073b04343b2b3827382b34287b1b2717321432142b771b4b27387b2b382b182b072b27173517460716076207320)) = box23791_0_gram10_run0 := by decide +kernel

private theorem box23791_0_gram10_run : box23791_0_gram8_right.bind (run row23791Orientation.signs 23 0xb073b04343b2b3827382b34287b1b2717321432142b771b4b27387b2b382b182b072b27173517460716076207320) = box23791_0_gram10_run0 :=
  box23791_0_gram10_run0_eq

def box23791_0_gram10 : Tree 12 := .close 23 0xb073b04343b2b3827382b34287b1b2717321432142b771b4b27387b2b382b182b072b27173517460716076207320
private theorem box23791_0_gram10_checked : box23791_0_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box23791_0_gram10_run (by decide +kernel)

def box23791_0_gram8 : Tree 12 := .split 56 0x84b1b281b184b382b18284b1b287b184b18284b1438182618721b287b184b182813284b1648182618721b287b1826432813287618261872171603210b287b184635261528132826121607620712032106152605281328261502121606052813276818761826150217120612042103210 0 7 (138094878956355) box23791_0_gram9 box23791_0_gram10
private theorem box23791_0_gram8_checked : box23791_0_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box23791_0_gram8_run box23791_0_gram8_left_eq box23791_0_gram8_right_eq box23791_0_gram9_checked box23791_0_gram10_checked

private def box23791_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram7_right.bind (run row23791Orientation.signs 32 0xb164b182813264b1b6816481826164909480b184b273986384b2b382b1826352615260528132803284b16481826173215321502121307120321042b7b184b273b382b1827321213071203210b273b382615282618061425173215490213071203210b28761528132872150212130732071203210))).map Grid.toRows)
private def box23791_0_gram11_run0 : Option (Grid 12) := box23791_0_gram11_run0Rows.map Grid.ofRows
private theorem box23791_0_gram11_run0_eq : (box23791_0_gram7_right.bind (run row23791Orientation.signs 32 0xb164b182813264b1b6816481826164909480b184b273986384b2b382b1826352615260528132803284b16481826173215321502121307120321042b7b184b273b382b1827321213071203210b273b382615282618061425173215490213071203210b28761528132872150212130732071203210)) = box23791_0_gram11_run0 := by decide +kernel

private def box23791_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram11_run0.bind (run row23791Orientation.signs 26 0xb164b182813264b1b6816481826164909480b184b273986384b2b382b1826352615260528132803284b164818261732153215021))).map Grid.toRows)
private def box23791_0_gram11_run32 : Option (Grid 12) := box23791_0_gram11_run32Rows.map Grid.ofRows
private theorem box23791_0_gram11_run32_eq : (box23791_0_gram11_run0.bind (run row23791Orientation.signs 26 0xb164b182813264b1b6816481826164909480b184b273986384b2b382b1826352615260528132803284b164818261732153215021)) = box23791_0_gram11_run32 := by decide +kernel

private theorem box23791_0_gram11_run : box23791_0_gram7_right.bind (run row23791Orientation.signs 58 0xb164b182813264b1b6816481826164909480b184b273986384b2b382b1826352615260528132803284b16481826173215321502121307120321042b7b184b273b382b1827321213071203210b273b382615282618061425173215490213071203210b28761528132872150212130732071203210) = box23791_0_gram11_run32 :=
  run_from_eq row23791Orientation.signs 32 26 0xb164b182813264b1b6816481826164909480b184b273986384b2b382b1826352615260528132803284b16481826173215321502121307120321042b7b184b273b382b1827321213071203210b273b382615282618061425173215490213071203210b28761528132872150212130732071203210 box23791_0_gram11_run0_eq (box23791_0_gram11_run32_eq)

def box23791_0_gram11 : Tree 12 := .close 58 0xb164b182813264b1b6816481826164909480b184b273986384b2b382b1826352615260528132803284b16481826173215321502121307120321042b7b184b273b382b1827321213071203210b273b382615282618061425173215490213071203210b28761528132872150212130732071203210
private theorem box23791_0_gram11_checked : box23791_0_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box23791_0_gram11_run (by decide +kernel)

def box23791_0_gram7 : Tree 12 := .split 0 0x0 1 2 (77416948806765) box23791_0_gram8 box23791_0_gram11
private theorem box23791_0_gram7_checked : box23791_0_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box23791_0_gram7_run box23791_0_gram7_left_eq box23791_0_gram7_right_eq box23791_0_gram8_checked box23791_0_gram11_checked

private theorem box23791_0_gram12_run : box23791_0_gram6_right.bind (run row23791Orientation.signs 0 0x0) = box23791_0_gram6_right :=
  run_from_zero row23791Orientation.signs 0 box23791_0_gram6_right

private def box23791_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram6_right 0 0 1 2 (77416948806765) false).map Grid.toRows)
private def box23791_0_gram12_left : Option (Grid 12) := box23791_0_gram12_leftRows.map Grid.ofRows
private theorem box23791_0_gram12_left_eq : splitChild? row23791Orientation.signs box23791_0_gram6_right 0 0 1 2 (77416948806765) false = box23791_0_gram12_left := by decide +kernel

private def box23791_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_0_gram6_right 0 0 1 2 (77416948806765) true).map Grid.toRows)
private def box23791_0_gram12_right : Option (Grid 12) := box23791_0_gram12_rightRows.map Grid.ofRows
private theorem box23791_0_gram12_right_eq : splitChild? row23791Orientation.signs box23791_0_gram6_right 0 0 1 2 (77416948806765) true = box23791_0_gram12_right := by decide +kernel

private def box23791_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram12_left.bind (run row23791Orientation.signs 32 0x32b7b283b382b372b281b27182b7b184813284b1b281826187217321b18261528132b2718261716021603210b287b18461526052843281328761826176215021716021606052813282617621502173207120612042103210))).map Grid.toRows)
private def box23791_0_gram13_run0 : Option (Grid 12) := box23791_0_gram13_run0Rows.map Grid.ofRows
private theorem box23791_0_gram13_run0_eq : (box23791_0_gram12_left.bind (run row23791Orientation.signs 32 0x32b7b283b382b372b281b27182b7b184813284b1b281826187217321b18261528132b2718261716021603210b287b18461526052843281328761826176215021716021606052813282617621502173207120612042103210)) = box23791_0_gram13_run0 := by decide +kernel

private def box23791_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram13_run0.bind (run row23791Orientation.signs 12 0x32b7b283b382b372b281b27182b7b184813284b1b2818261))).map Grid.toRows)
private def box23791_0_gram13_run32 : Option (Grid 12) := box23791_0_gram13_run32Rows.map Grid.ofRows
private theorem box23791_0_gram13_run32_eq : (box23791_0_gram13_run0.bind (run row23791Orientation.signs 12 0x32b7b283b382b372b281b27182b7b184813284b1b2818261)) = box23791_0_gram13_run32 := by decide +kernel

private theorem box23791_0_gram13_run : box23791_0_gram12_left.bind (run row23791Orientation.signs 44 0x32b7b283b382b372b281b27182b7b184813284b1b281826187217321b18261528132b2718261716021603210b287b18461526052843281328761826176215021716021606052813282617621502173207120612042103210) = box23791_0_gram13_run32 :=
  run_from_eq row23791Orientation.signs 32 12 0x32b7b283b382b372b281b27182b7b184813284b1b281826187217321b18261528132b2718261716021603210b287b18461526052843281328761826176215021716021606052813282617621502173207120612042103210 box23791_0_gram13_run0_eq (box23791_0_gram13_run32_eq)

def box23791_0_gram13 : Tree 12 := .close 44 0x32b7b283b382b372b281b27182b7b184813284b1b281826187217321b18261528132b2718261716021603210b287b18461526052843281328761826176215021716021606052813282617621502173207120612042103210
private theorem box23791_0_gram13_checked : box23791_0_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box23791_0_gram13_run (by decide +kernel)

private def box23791_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram12_right.bind (run row23791Orientation.signs 32 0xb372b281826121303210b184b27384b2b3827382813284b1826142312130321042b7b27387b243b2b382b18261528132826142517321549021307120321042b7b273b38261528132826173215021213071203210b287615287328132872173212130732071203210))).map Grid.toRows)
private def box23791_0_gram14_run0 : Option (Grid 12) := box23791_0_gram14_run0Rows.map Grid.ofRows
private theorem box23791_0_gram14_run0_eq : (box23791_0_gram12_right.bind (run row23791Orientation.signs 32 0xb372b281826121303210b184b27384b2b3827382813284b1826142312130321042b7b27387b243b2b382b18261528132826142517321549021307120321042b7b273b38261528132826173215021213071203210b287615287328132872173212130732071203210)) = box23791_0_gram14_run0 := by decide +kernel

private def box23791_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_0_gram14_run0.bind (run row23791Orientation.signs 20 0xb372b281826121303210b184b27384b2b3827382813284b1826142312130321042b7b27387b243b2))).map Grid.toRows)
private def box23791_0_gram14_run32 : Option (Grid 12) := box23791_0_gram14_run32Rows.map Grid.ofRows
private theorem box23791_0_gram14_run32_eq : (box23791_0_gram14_run0.bind (run row23791Orientation.signs 20 0xb372b281826121303210b184b27384b2b3827382813284b1826142312130321042b7b27387b243b2)) = box23791_0_gram14_run32 := by decide +kernel

private theorem box23791_0_gram14_run : box23791_0_gram12_right.bind (run row23791Orientation.signs 52 0xb372b281826121303210b184b27384b2b3827382813284b1826142312130321042b7b27387b243b2b382b18261528132826142517321549021307120321042b7b273b38261528132826173215021213071203210b287615287328132872173212130732071203210) = box23791_0_gram14_run32 :=
  run_from_eq row23791Orientation.signs 32 20 0xb372b281826121303210b184b27384b2b3827382813284b1826142312130321042b7b27387b243b2b382b18261528132826142517321549021307120321042b7b273b38261528132826173215021213071203210b287615287328132872173212130732071203210 box23791_0_gram14_run0_eq (box23791_0_gram14_run32_eq)

def box23791_0_gram14 : Tree 12 := .close 52 0xb372b281826121303210b184b27384b2b3827382813284b1826142312130321042b7b27387b243b2b382b18261528132826142517321549021307120321042b7b273b38261528132826173215021213071203210b287615287328132872173212130732071203210
private theorem box23791_0_gram14_checked : box23791_0_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box23791_0_gram14_run (by decide +kernel)

def box23791_0_gram12 : Tree 12 := .split 0 0x0 1 2 (77416948806765) box23791_0_gram13 box23791_0_gram14
private theorem box23791_0_gram12_checked : box23791_0_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box23791_0_gram12_run box23791_0_gram12_left_eq box23791_0_gram12_right_eq box23791_0_gram13_checked box23791_0_gram14_checked

def box23791_0_gram6 : Tree 12 := .split 5 0x21303210216021303210 0 7 (160115692319385) box23791_0_gram7 box23791_0_gram12
private theorem box23791_0_gram6_checked : box23791_0_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_0_gram6_run box23791_0_gram6_left_eq box23791_0_gram6_right_eq box23791_0_gram7_checked box23791_0_gram12_checked

def box23791_0_gram0 : Tree 12 := .split 0 0x0 0 7 (116074065593325) box23791_0_gram1 box23791_0_gram6
private theorem box23791_0_gram0_checked : box23791_0_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_0_start = true :=
  Tree.checkToFrom_split_eq box23791_0_gram0_run box23791_0_gram0_left_eq box23791_0_gram0_right_eq box23791_0_gram1_checked box23791_0_gram6_checked

def box23791_0 : CoherenceTree 12 := .box box23791_0_gram0

theorem box23791_0_checked : box23791_0.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box23791_0_gram0)
    box23791_0_start_eq box23791_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
