module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box28022_7_start : Option (Grid 12) := box28022_7_startRows.map Grid.ofRows
private theorem box28022_7_start_eq : (some (angleStart row28022Pattern row28022Cuts (206373934487043, 206743370393976))) = box28022_7_start := by decide +kernel

private def box28022_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_start.bind (run row28022Orientation.signs 8 0x634054a3a153a053a043869160918640))).map Grid.toRows)
private def box28022_7_gram0_run0 : Option (Grid 12) := box28022_7_gram0_run0Rows.map Grid.ofRows
private theorem box28022_7_gram0_run0_eq : (box28022_7_start.bind (run row28022Orientation.signs 8 0x634054a3a153a053a043869160918640)) = box28022_7_gram0_run0 := by decide +kernel

private theorem box28022_7_gram0_run : box28022_7_start.bind (run row28022Orientation.signs 8 0x634054a3a153a053a043869160918640) = box28022_7_gram0_run0 :=
  box28022_7_gram0_run0_eq

private def box28022_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram0_run0 0 0 3 11 (-113944985933378) false).map Grid.toRows)
private def box28022_7_gram0_left : Option (Grid 12) := box28022_7_gram0_leftRows.map Grid.ofRows
private theorem box28022_7_gram0_left_eq : splitChild? row28022Orientation.signs box28022_7_gram0_run0 0 0 3 11 (-113944985933378) false = box28022_7_gram0_left := by decide +kernel

private def box28022_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram0_run0 0 0 3 11 (-113944985933378) true).map Grid.toRows)
private def box28022_7_gram0_right : Option (Grid 12) := box28022_7_gram0_rightRows.map Grid.ofRows
private theorem box28022_7_gram0_right_eq : splitChild? row28022Orientation.signs box28022_7_gram0_run0 0 0 3 11 (-113944985933378) true = box28022_7_gram0_right := by decide +kernel

private def box28022_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_7_gram1_run0 : Option (Grid 12) := box28022_7_gram1_run0Rows.map Grid.ofRows
private theorem box28022_7_gram1_run0_eq : (box28022_7_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_7_gram1_run0 := by decide +kernel

private theorem box28022_7_gram1_run : box28022_7_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_7_gram1_run0 :=
  box28022_7_gram1_run0_eq

private def box28022_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram1_run0 0 0 1 11 (79344146749621) false).map Grid.toRows)
private def box28022_7_gram1_left : Option (Grid 12) := box28022_7_gram1_leftRows.map Grid.ofRows
private theorem box28022_7_gram1_left_eq : splitChild? row28022Orientation.signs box28022_7_gram1_run0 0 0 1 11 (79344146749621) false = box28022_7_gram1_left := by decide +kernel

private def box28022_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram1_run0 0 0 1 11 (79344146749621) true).map Grid.toRows)
private def box28022_7_gram1_right : Option (Grid 12) := box28022_7_gram1_rightRows.map Grid.ofRows
private theorem box28022_7_gram1_right_eq : splitChild? row28022Orientation.signs box28022_7_gram1_run0 0 0 1 11 (79344146749621) true = box28022_7_gram1_right := by decide +kernel

private def box28022_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram1_left.bind (run row28022Orientation.signs 32 0xa321a2903290219032809260a287a1b560b4b184b084a964a8939083ba63a953a053a943a643609295b150b1b69163918291b0918091b48194819261b49063902160b398b198b0986184b0846084849381939183908398b186b1b691b091))).map Grid.toRows)
private def box28022_7_gram2_run0 : Option (Grid 12) := box28022_7_gram2_run0Rows.map Grid.ofRows
private theorem box28022_7_gram2_run0_eq : (box28022_7_gram1_left.bind (run row28022Orientation.signs 32 0xa321a2903290219032809260a287a1b560b4b184b084a964a8939083ba63a953a053a943a643609295b150b1b69163918291b0918091b48194819261b49063902160b398b198b0986184b0846084849381939183908398b186b1b691b091)) = box28022_7_gram2_run0 := by decide +kernel

private def box28022_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram2_run0.bind (run row28022Orientation.signs 15 0xa321a2903290219032809260a287a1b560b4b184b084a964a8939083ba63))).map Grid.toRows)
private def box28022_7_gram2_run32 : Option (Grid 12) := box28022_7_gram2_run32Rows.map Grid.ofRows
private theorem box28022_7_gram2_run32_eq : (box28022_7_gram2_run0.bind (run row28022Orientation.signs 15 0xa321a2903290219032809260a287a1b560b4b184b084a964a8939083ba63)) = box28022_7_gram2_run32 := by decide +kernel

private theorem box28022_7_gram2_run : box28022_7_gram1_left.bind (run row28022Orientation.signs 47 0xa321a2903290219032809260a287a1b560b4b184b084a964a8939083ba63a953a053a943a643609295b150b1b69163918291b0918091b48194819261b49063902160b398b198b0986184b0846084849381939183908398b186b1b691b091) = box28022_7_gram2_run32 :=
  run_from_eq row28022Orientation.signs 32 15 0xa321a2903290219032809260a287a1b560b4b184b084a964a8939083ba63a953a053a943a643609295b150b1b69163918291b0918091b48194819261b49063902160b398b198b0986184b0846084849381939183908398b186b1b691b091 box28022_7_gram2_run0_eq (box28022_7_gram2_run32_eq)

def box28022_7_gram2 : Tree 12 := .close 47 0xa321a2903290219032809260a287a1b560b4b184b084a964a8939083ba63a953a053a943a643609295b150b1b69163918291b0918091b48194819261b49063902160b398b198b0986184b0846084849381939183908398b186b1b691b091
private theorem box28022_7_gram2_checked : box28022_7_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_7_gram2_run (by decide +kernel)

private def box28022_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram1_right.bind (run row28022Orientation.signs 3 0xb043b493b381))).map Grid.toRows)
private def box28022_7_gram3_run0 : Option (Grid 12) := box28022_7_gram3_run0Rows.map Grid.ofRows
private theorem box28022_7_gram3_run0_eq : (box28022_7_gram1_right.bind (run row28022Orientation.signs 3 0xb043b493b381)) = box28022_7_gram3_run0 := by decide +kernel

private theorem box28022_7_gram3_run : box28022_7_gram1_right.bind (run row28022Orientation.signs 3 0xb043b493b381) = box28022_7_gram3_run0 :=
  box28022_7_gram3_run0_eq

private def box28022_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram3_run0 0 0 3 11 (-147105280353516) false).map Grid.toRows)
private def box28022_7_gram3_left : Option (Grid 12) := box28022_7_gram3_leftRows.map Grid.ofRows
private theorem box28022_7_gram3_left_eq : splitChild? row28022Orientation.signs box28022_7_gram3_run0 0 0 3 11 (-147105280353516) false = box28022_7_gram3_left := by decide +kernel

private def box28022_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram3_run0 0 0 3 11 (-147105280353516) true).map Grid.toRows)
private def box28022_7_gram3_right : Option (Grid 12) := box28022_7_gram3_rightRows.map Grid.ofRows
private theorem box28022_7_gram3_right_eq : splitChild? row28022Orientation.signs box28022_7_gram3_run0 0 0 3 11 (-147105280353516) true = box28022_7_gram3_right := by decide +kernel

private def box28022_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_7_gram4_run0 : Option (Grid 12) := box28022_7_gram4_run0Rows.map Grid.ofRows
private theorem box28022_7_gram4_run0_eq : (box28022_7_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_7_gram4_run0 := by decide +kernel

private theorem box28022_7_gram4_run : box28022_7_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_7_gram4_run0 :=
  box28022_7_gram4_run0_eq

def box28022_7_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_7_gram4_checked : box28022_7_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_7_gram4_run (by decide +kernel)

private def box28022_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram3_right.bind (run row28022Orientation.signs 32 0xa092a062a952a29152916091926195b02190a94052a7a287a964a893a653a053829150919261526195b0219063946184a9649143869165915091926195b02160a940a6409430618460848493819391839083b04350b18691809198b3b493b183b083))).map Grid.toRows)
private def box28022_7_gram5_run0 : Option (Grid 12) := box28022_7_gram5_run0Rows.map Grid.ofRows
private theorem box28022_7_gram5_run0_eq : (box28022_7_gram3_right.bind (run row28022Orientation.signs 32 0xa092a062a952a29152916091926195b02190a94052a7a287a964a893a653a053829150919261526195b0219063946184a9649143869165915091926195b02160a940a6409430618460848493819391839083b04350b18691809198b3b493b183b083)) = box28022_7_gram5_run0 := by decide +kernel

private def box28022_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram5_run0.bind (run row28022Orientation.signs 17 0xa092a062a952a29152916091926195b02190a94052a7a287a964a893a653a0538291))).map Grid.toRows)
private def box28022_7_gram5_run32 : Option (Grid 12) := box28022_7_gram5_run32Rows.map Grid.ofRows
private theorem box28022_7_gram5_run32_eq : (box28022_7_gram5_run0.bind (run row28022Orientation.signs 17 0xa092a062a952a29152916091926195b02190a94052a7a287a964a893a653a0538291)) = box28022_7_gram5_run32 := by decide +kernel

private theorem box28022_7_gram5_run : box28022_7_gram3_right.bind (run row28022Orientation.signs 49 0xa092a062a952a29152916091926195b02190a94052a7a287a964a893a653a053829150919261526195b0219063946184a9649143869165915091926195b02160a940a6409430618460848493819391839083b04350b18691809198b3b493b183b083) = box28022_7_gram5_run32 :=
  run_from_eq row28022Orientation.signs 32 17 0xa092a062a952a29152916091926195b02190a94052a7a287a964a893a653a053829150919261526195b0219063946184a9649143869165915091926195b02160a940a6409430618460848493819391839083b04350b18691809198b3b493b183b083 box28022_7_gram5_run0_eq (box28022_7_gram5_run32_eq)

def box28022_7_gram5 : Tree 12 := .close 49 0xa092a062a952a29152916091926195b02190a94052a7a287a964a893a653a053829150919261526195b0219063946184a9649143869165915091926195b02160a940a6409430618460848493819391839083b04350b18691809198b3b493b183b083
private theorem box28022_7_gram5_checked : box28022_7_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_7_gram5_run (by decide +kernel)

def box28022_7_gram3 : Tree 12 := .split 3 0xb043b493b381 3 11 (-147105280353516) box28022_7_gram4 box28022_7_gram5
private theorem box28022_7_gram3_checked : box28022_7_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_7_gram3_run box28022_7_gram3_left_eq box28022_7_gram3_right_eq box28022_7_gram4_checked box28022_7_gram5_checked

def box28022_7_gram1 : Tree 12 := .split 1 0xb493 1 11 (79344146749621) box28022_7_gram2 box28022_7_gram3
private theorem box28022_7_gram1_checked : box28022_7_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_7_gram1_run box28022_7_gram1_left_eq box28022_7_gram1_right_eq box28022_7_gram2_checked box28022_7_gram3_checked

private theorem box28022_7_gram6_run : box28022_7_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_7_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_7_gram0_right

private def box28022_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram0_right 0 0 1 11 (82311916275172) false).map Grid.toRows)
private def box28022_7_gram6_left : Option (Grid 12) := box28022_7_gram6_leftRows.map Grid.ofRows
private theorem box28022_7_gram6_left_eq : splitChild? row28022Orientation.signs box28022_7_gram0_right 0 0 1 11 (82311916275172) false = box28022_7_gram6_left := by decide +kernel

private def box28022_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram0_right 0 0 1 11 (82311916275172) true).map Grid.toRows)
private def box28022_7_gram6_right : Option (Grid 12) := box28022_7_gram6_rightRows.map Grid.ofRows
private theorem box28022_7_gram6_right_eq : splitChild? row28022Orientation.signs box28022_7_gram0_right 0 0 1 11 (82311916275172) true = box28022_7_gram6_right := by decide +kernel

private def box28022_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram6_left.bind (run row28022Orientation.signs 10 0xb841b431b430b130b410b398b093908398b1b091))).map Grid.toRows)
private def box28022_7_gram7_run0 : Option (Grid 12) := box28022_7_gram7_run0Rows.map Grid.ofRows
private theorem box28022_7_gram7_run0_eq : (box28022_7_gram6_left.bind (run row28022Orientation.signs 10 0xb841b431b430b130b410b398b093908398b1b091)) = box28022_7_gram7_run0 := by decide +kernel

private theorem box28022_7_gram7_run : box28022_7_gram6_left.bind (run row28022Orientation.signs 10 0xb841b431b430b130b410b398b093908398b1b091) = box28022_7_gram7_run0 :=
  box28022_7_gram7_run0_eq

def box28022_7_gram7 : Tree 12 := .close 10 0xb841b431b430b130b410b398b093908398b1b091
private theorem box28022_7_gram7_checked : box28022_7_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_7_gram7_run (by decide +kernel)

private def box28022_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram6_right.bind (run row28022Orientation.signs 5 0xb451b19595b15091b195))).map Grid.toRows)
private def box28022_7_gram8_run0 : Option (Grid 12) := box28022_7_gram8_run0Rows.map Grid.ofRows
private theorem box28022_7_gram8_run0_eq : (box28022_7_gram6_right.bind (run row28022Orientation.signs 5 0xb451b19595b15091b195)) = box28022_7_gram8_run0 := by decide +kernel

private theorem box28022_7_gram8_run : box28022_7_gram6_right.bind (run row28022Orientation.signs 5 0xb451b19595b15091b195) = box28022_7_gram8_run0 :=
  box28022_7_gram8_run0_eq

private def box28022_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram8_run0 0 0 3 11 (-67545793703079) false).map Grid.toRows)
private def box28022_7_gram8_left : Option (Grid 12) := box28022_7_gram8_leftRows.map Grid.ofRows
private theorem box28022_7_gram8_left_eq : splitChild? row28022Orientation.signs box28022_7_gram8_run0 0 0 3 11 (-67545793703079) false = box28022_7_gram8_left := by decide +kernel

private def box28022_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram8_run0 0 0 3 11 (-67545793703079) true).map Grid.toRows)
private def box28022_7_gram8_right : Option (Grid 12) := box28022_7_gram8_rightRows.map Grid.ofRows
private theorem box28022_7_gram8_right_eq : splitChild? row28022Orientation.signs box28022_7_gram8_run0 0 0 3 11 (-67545793703079) true = box28022_7_gram8_right := by decide +kernel

private theorem box28022_7_gram9_run : box28022_7_gram8_left.bind (run row28022Orientation.signs 0 0x0) = box28022_7_gram8_left :=
  run_from_zero row28022Orientation.signs 0 box28022_7_gram8_left

private def box28022_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram8_left 0 0 1 11 (109770326017733) false).map Grid.toRows)
private def box28022_7_gram9_left : Option (Grid 12) := box28022_7_gram9_leftRows.map Grid.ofRows
private theorem box28022_7_gram9_left_eq : splitChild? row28022Orientation.signs box28022_7_gram8_left 0 0 1 11 (109770326017733) false = box28022_7_gram9_left := by decide +kernel

private def box28022_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram8_left 0 0 1 11 (109770326017733) true).map Grid.toRows)
private def box28022_7_gram9_right : Option (Grid 12) := box28022_7_gram9_rightRows.map Grid.ofRows
private theorem box28022_7_gram9_right_eq : splitChild? row28022Orientation.signs box28022_7_gram8_left 0 0 1 11 (109770326017733) true = box28022_7_gram9_right := by decide +kernel

private def box28022_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram9_left.bind (run row28022Orientation.signs 13 0x65a4a6405410a05365b165915091b481b451549395b1b691b091))).map Grid.toRows)
private def box28022_7_gram10_run0 : Option (Grid 12) := box28022_7_gram10_run0Rows.map Grid.ofRows
private theorem box28022_7_gram10_run0_eq : (box28022_7_gram9_left.bind (run row28022Orientation.signs 13 0x65a4a6405410a05365b165915091b481b451549395b1b691b091)) = box28022_7_gram10_run0 := by decide +kernel

private theorem box28022_7_gram10_run : box28022_7_gram9_left.bind (run row28022Orientation.signs 13 0x65a4a6405410a05365b165915091b481b451549395b1b691b091) = box28022_7_gram10_run0 :=
  box28022_7_gram10_run0_eq

private def box28022_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram10_run0 0 0 3 11 (-90745389818229) false).map Grid.toRows)
private def box28022_7_gram10_left : Option (Grid 12) := box28022_7_gram10_leftRows.map Grid.ofRows
private theorem box28022_7_gram10_left_eq : splitChild? row28022Orientation.signs box28022_7_gram10_run0 0 0 3 11 (-90745389818229) false = box28022_7_gram10_left := by decide +kernel

private def box28022_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram10_run0 0 0 3 11 (-90745389818229) true).map Grid.toRows)
private def box28022_7_gram10_right : Option (Grid 12) := box28022_7_gram10_rightRows.map Grid.ofRows
private theorem box28022_7_gram10_right_eq : splitChild? row28022Orientation.signs box28022_7_gram10_run0 0 0 3 11 (-90745389818229) true = box28022_7_gram10_right := by decide +kernel

private def box28022_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram10_left.bind (run row28022Orientation.signs 32 0x60925091926195b02160a964a653609265915091926195b021606395509195b0b0915091534195b0943065a484939083a65354b1869154b063b460b498b3b493b083))).map Grid.toRows)
private def box28022_7_gram11_run0 : Option (Grid 12) := box28022_7_gram11_run0Rows.map Grid.ofRows
private theorem box28022_7_gram11_run0_eq : (box28022_7_gram10_left.bind (run row28022Orientation.signs 32 0x60925091926195b02160a964a653609265915091926195b021606395509195b0b0915091534195b0943065a484939083a65354b1869154b063b460b498b3b493b083)) = box28022_7_gram11_run0 := by decide +kernel

private def box28022_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram11_run0.bind (run row28022Orientation.signs 1 0x6092))).map Grid.toRows)
private def box28022_7_gram11_run32 : Option (Grid 12) := box28022_7_gram11_run32Rows.map Grid.ofRows
private theorem box28022_7_gram11_run32_eq : (box28022_7_gram11_run0.bind (run row28022Orientation.signs 1 0x6092)) = box28022_7_gram11_run32 := by decide +kernel

private theorem box28022_7_gram11_run : box28022_7_gram10_left.bind (run row28022Orientation.signs 33 0x60925091926195b02160a964a653609265915091926195b021606395509195b0b0915091534195b0943065a484939083a65354b1869154b063b460b498b3b493b083) = box28022_7_gram11_run32 :=
  run_from_eq row28022Orientation.signs 32 1 0x60925091926195b02160a964a653609265915091926195b021606395509195b0b0915091534195b0943065a484939083a65354b1869154b063b460b498b3b493b083 box28022_7_gram11_run0_eq (box28022_7_gram11_run32_eq)

private def box28022_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram11_run32 0 0 1 11 (96041121146452) false).map Grid.toRows)
private def box28022_7_gram11_left : Option (Grid 12) := box28022_7_gram11_leftRows.map Grid.ofRows
private theorem box28022_7_gram11_left_eq : splitChild? row28022Orientation.signs box28022_7_gram11_run32 0 0 1 11 (96041121146452) false = box28022_7_gram11_left := by decide +kernel

private def box28022_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_7_gram11_run32 0 0 1 11 (96041121146452) true).map Grid.toRows)
private def box28022_7_gram11_right : Option (Grid 12) := box28022_7_gram11_rightRows.map Grid.ofRows
private theorem box28022_7_gram11_right_eq : splitChild? row28022Orientation.signs box28022_7_gram11_run32 0 0 1 11 (96041121146452) true = box28022_7_gram11_right := by decide +kernel

private def box28022_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram11_left.bind (run row28022Orientation.signs 27 0x50a4a062a691a2915091a9619261a63195b021909260a287a1b563b460b46184ba64a89384939083a95398b195b154b1b691b091b481))).map Grid.toRows)
private def box28022_7_gram12_run0 : Option (Grid 12) := box28022_7_gram12_run0Rows.map Grid.ofRows
private theorem box28022_7_gram12_run0_eq : (box28022_7_gram11_left.bind (run row28022Orientation.signs 27 0x50a4a062a691a2915091a9619261a63195b021909260a287a1b563b460b46184ba64a89384939083a95398b195b154b1b691b091b481)) = box28022_7_gram12_run0 := by decide +kernel

private theorem box28022_7_gram12_run : box28022_7_gram11_left.bind (run row28022Orientation.signs 27 0x50a4a062a691a2915091a9619261a63195b021909260a287a1b563b460b46184ba64a89384939083a95398b195b154b1b691b091b481) = box28022_7_gram12_run0 :=
  box28022_7_gram12_run0_eq

def box28022_7_gram12 : Tree 12 := .close 27 0x50a4a062a691a2915091a9619261a63195b021909260a287a1b563b460b46184ba64a89384939083a95398b195b154b1b691b091b481
private theorem box28022_7_gram12_checked : box28022_7_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box28022_7_gram12_run (by decide +kernel)

private def box28022_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram11_right.bind (run row28022Orientation.signs 32 0x90629281216082a7218660b4a893a95391436092b6918691a2919281926195b0216082a7a1b560b4a964ba93a8939483a95391436092b691a291b09150919261534195b02160a1b591b560b4a96494b3ba93a95354b1b691b451b05195b0))).map Grid.toRows)
private def box28022_7_gram13_run0 : Option (Grid 12) := box28022_7_gram13_run0Rows.map Grid.ofRows
private theorem box28022_7_gram13_run0_eq : (box28022_7_gram11_right.bind (run row28022Orientation.signs 32 0x90629281216082a7218660b4a893a95391436092b6918691a2919281926195b0216082a7a1b560b4a964ba93a8939483a95391436092b691a291b09150919261534195b02160a1b591b560b4a96494b3ba93a95354b1b691b451b05195b0)) = box28022_7_gram13_run0 := by decide +kernel

private def box28022_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram13_run0.bind (run row28022Orientation.signs 15 0x90629281216082a7218660b4a893a95391436092b6918691a29192819261))).map Grid.toRows)
private def box28022_7_gram13_run32 : Option (Grid 12) := box28022_7_gram13_run32Rows.map Grid.ofRows
private theorem box28022_7_gram13_run32_eq : (box28022_7_gram13_run0.bind (run row28022Orientation.signs 15 0x90629281216082a7218660b4a893a95391436092b6918691a29192819261)) = box28022_7_gram13_run32 := by decide +kernel

private theorem box28022_7_gram13_run : box28022_7_gram11_right.bind (run row28022Orientation.signs 47 0x90629281216082a7218660b4a893a95391436092b6918691a2919281926195b0216082a7a1b560b4a964ba93a8939483a95391436092b691a291b09150919261534195b02160a1b591b560b4a96494b3ba93a95354b1b691b451b05195b0) = box28022_7_gram13_run32 :=
  run_from_eq row28022Orientation.signs 32 15 0x90629281216082a7218660b4a893a95391436092b6918691a2919281926195b0216082a7a1b560b4a964ba93a8939483a95391436092b691a291b09150919261534195b02160a1b591b560b4a96494b3ba93a95354b1b691b451b05195b0 box28022_7_gram13_run0_eq (box28022_7_gram13_run32_eq)

def box28022_7_gram13 : Tree 12 := .close 47 0x90629281216082a7218660b4a893a95391436092b6918691a2919281926195b0216082a7a1b560b4a964ba93a8939483a95391436092b691a291b09150919261534195b02160a1b591b560b4a96494b3ba93a95354b1b691b451b05195b0
private theorem box28022_7_gram13_checked : box28022_7_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box28022_7_gram13_run (by decide +kernel)

def box28022_7_gram11 : Tree 12 := .split 33 0x60925091926195b02160a964a653609265915091926195b021606395509195b0b0915091534195b0943065a484939083a65354b1869154b063b460b498b3b493b083 1 11 (96041121146452) box28022_7_gram12 box28022_7_gram13
private theorem box28022_7_gram11_checked : box28022_7_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box28022_7_gram11_run box28022_7_gram11_left_eq box28022_7_gram11_right_eq box28022_7_gram12_checked box28022_7_gram13_checked

private def box28022_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram10_right.bind (run row28022Orientation.signs 32 0x906292a0a287a0b460b4a964a86494b3ba539053a062b691a6918691a29150919261826195b0ba902160b430b410a19560b46184a953b0536092b69186915091926195b02160b430b41060b46184a964a653b05386916591509195b063b498b394b350b3b493b053b043))).map Grid.toRows)
private def box28022_7_gram14_run0 : Option (Grid 12) := box28022_7_gram14_run0Rows.map Grid.ofRows
private theorem box28022_7_gram14_run0_eq : (box28022_7_gram10_right.bind (run row28022Orientation.signs 32 0x906292a0a287a0b460b4a964a86494b3ba539053a062b691a6918691a29150919261826195b0ba902160b430b410a19560b46184a953b0536092b69186915091926195b02160b430b41060b46184a964a653b05386916591509195b063b498b394b350b3b493b053b043)) = box28022_7_gram14_run0 := by decide +kernel

private def box28022_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram14_run0.bind (run row28022Orientation.signs 21 0x906292a0a287a0b460b4a964a86494b3ba539053a062b691a6918691a29150919261826195b0ba902160))).map Grid.toRows)
private def box28022_7_gram14_run32 : Option (Grid 12) := box28022_7_gram14_run32Rows.map Grid.ofRows
private theorem box28022_7_gram14_run32_eq : (box28022_7_gram14_run0.bind (run row28022Orientation.signs 21 0x906292a0a287a0b460b4a964a86494b3ba539053a062b691a6918691a29150919261826195b0ba902160)) = box28022_7_gram14_run32 := by decide +kernel

private theorem box28022_7_gram14_run : box28022_7_gram10_right.bind (run row28022Orientation.signs 53 0x906292a0a287a0b460b4a964a86494b3ba539053a062b691a6918691a29150919261826195b0ba902160b430b410a19560b46184a953b0536092b69186915091926195b02160b430b41060b46184a964a653b05386916591509195b063b498b394b350b3b493b053b043) = box28022_7_gram14_run32 :=
  run_from_eq row28022Orientation.signs 32 21 0x906292a0a287a0b460b4a964a86494b3ba539053a062b691a6918691a29150919261826195b0ba902160b430b410a19560b46184a953b0536092b69186915091926195b02160b430b41060b46184a964a653b05386916591509195b063b498b394b350b3b493b053b043 box28022_7_gram14_run0_eq (box28022_7_gram14_run32_eq)

def box28022_7_gram14 : Tree 12 := .close 53 0x906292a0a287a0b460b4a964a86494b3ba539053a062b691a6918691a29150919261826195b0ba902160b430b410a19560b46184a953b0536092b69186915091926195b02160b430b41060b46184a964a653b05386916591509195b063b498b394b350b3b493b053b043
private theorem box28022_7_gram14_checked : box28022_7_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box28022_7_gram14_run (by decide +kernel)

def box28022_7_gram10 : Tree 12 := .split 13 0x65a4a6405410a05365b165915091b481b451549395b1b691b091 3 11 (-90745389818229) box28022_7_gram11 box28022_7_gram14
private theorem box28022_7_gram10_checked : box28022_7_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box28022_7_gram10_run box28022_7_gram10_left_eq box28022_7_gram10_right_eq box28022_7_gram11_checked box28022_7_gram14_checked

private def box28022_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96161b5a19560b465a4a964a953a65395b1b691659154916391a951b451549092602160a640b1956394b493a05395b150b1b0916091943191b5b19595b1b051))).map Grid.toRows)
private def box28022_7_gram15_run0 : Option (Grid 12) := box28022_7_gram15_run0Rows.map Grid.ofRows
private theorem box28022_7_gram15_run0_eq : (box28022_7_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96161b5a19560b465a4a964a953a65395b1b691659154916391a951b451549092602160a640b1956394b493a05395b150b1b0916091943191b5b19595b1b051)) = box28022_7_gram15_run0 := by decide +kernel

private def box28022_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram15_run0.bind (run row28022Orientation.signs 4 0xa062a691a291a091))).map Grid.toRows)
private def box28022_7_gram15_run32 : Option (Grid 12) := box28022_7_gram15_run32Rows.map Grid.ofRows
private theorem box28022_7_gram15_run32_eq : (box28022_7_gram15_run0.bind (run row28022Orientation.signs 4 0xa062a691a291a091)) = box28022_7_gram15_run32 := by decide +kernel

private theorem box28022_7_gram15_run : box28022_7_gram9_right.bind (run row28022Orientation.signs 36 0xa062a691a291a091a96161b5a19560b465a4a964a953a65395b1b691659154916391a951b451549092602160a640b1956394b493a05395b150b1b0916091943191b5b19595b1b051) = box28022_7_gram15_run32 :=
  run_from_eq row28022Orientation.signs 32 4 0xa062a691a291a091a96161b5a19560b465a4a964a953a65395b1b691659154916391a951b451549092602160a640b1956394b493a05395b150b1b0916091943191b5b19595b1b051 box28022_7_gram15_run0_eq (box28022_7_gram15_run32_eq)

def box28022_7_gram15 : Tree 12 := .close 36 0xa062a691a291a091a96161b5a19560b465a4a964a953a65395b1b691659154916391a951b451549092602160a640b1956394b493a05395b150b1b0916091943191b5b19595b1b051
private theorem box28022_7_gram15_checked : box28022_7_gram15.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_7_gram15_run (by decide +kernel)

def box28022_7_gram9 : Tree 12 := .split 0 0x0 1 11 (109770326017733) box28022_7_gram10 box28022_7_gram15
private theorem box28022_7_gram9_checked : box28022_7_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_7_gram9_run box28022_7_gram9_left_eq box28022_7_gram9_right_eq box28022_7_gram10_checked box28022_7_gram15_checked

private def box28022_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram8_right.bind (run row28022Orientation.signs 32 0x70627681719071ba70ba97b8b7a8a087a19671a5a1b4a0b46084a864a9b3a8b380b3b083ba53b053a6918691b451504154a0a14075baa9b8b398a0b46184a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53))).map Grid.toRows)
private def box28022_7_gram16_run0 : Option (Grid 12) := box28022_7_gram16_run0Rows.map Grid.ofRows
private theorem box28022_7_gram16_run0_eq : (box28022_7_gram8_right.bind (run row28022Orientation.signs 32 0x70627681719071ba70ba97b8b7a8a087a19671a5a1b4a0b46084a864a9b3a8b380b3b083ba53b053a6918691b451504154a0a14075baa9b8b398a0b46184a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53)) = box28022_7_gram16_run0 := by decide +kernel

private def box28022_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_7_gram16_run0.bind (run row28022Orientation.signs 14 0x70627681719071ba70ba97b8b7a8a087a19671a5a1b4a0b46084a864))).map Grid.toRows)
private def box28022_7_gram16_run32 : Option (Grid 12) := box28022_7_gram16_run32Rows.map Grid.ofRows
private theorem box28022_7_gram16_run32_eq : (box28022_7_gram16_run0.bind (run row28022Orientation.signs 14 0x70627681719071ba70ba97b8b7a8a087a19671a5a1b4a0b46084a864)) = box28022_7_gram16_run32 := by decide +kernel

private theorem box28022_7_gram16_run : box28022_7_gram8_right.bind (run row28022Orientation.signs 46 0x70627681719071ba70ba97b8b7a8a087a19671a5a1b4a0b46084a864a9b3a8b380b3b083ba53b053a6918691b451504154a0a14075baa9b8b398a0b46184a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53) = box28022_7_gram16_run32 :=
  run_from_eq row28022Orientation.signs 32 14 0x70627681719071ba70ba97b8b7a8a087a19671a5a1b4a0b46084a864a9b3a8b380b3b083ba53b053a6918691b451504154a0a14075baa9b8b398a0b46184a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53 box28022_7_gram16_run0_eq (box28022_7_gram16_run32_eq)

def box28022_7_gram16 : Tree 12 := .close 46 0x70627681719071ba70ba97b8b7a8a087a19671a5a1b4a0b46084a864a9b3a8b380b3b083ba53b053a6918691b451504154a0a14075baa9b8b398a0b46184a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53
private theorem box28022_7_gram16_checked : box28022_7_gram16.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_7_gram16_run (by decide +kernel)

def box28022_7_gram8 : Tree 12 := .split 5 0xb451b19595b15091b195 3 11 (-67545793703079) box28022_7_gram9 box28022_7_gram16
private theorem box28022_7_gram8_checked : box28022_7_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_7_gram8_run box28022_7_gram8_left_eq box28022_7_gram8_right_eq box28022_7_gram9_checked box28022_7_gram16_checked

def box28022_7_gram6 : Tree 12 := .split 0 0x0 1 11 (82311916275172) box28022_7_gram7 box28022_7_gram8
private theorem box28022_7_gram6_checked : box28022_7_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_7_gram6_run box28022_7_gram6_left_eq box28022_7_gram6_right_eq box28022_7_gram7_checked box28022_7_gram8_checked

def box28022_7_gram0 : Tree 12 := .split 8 0x634054a3a153a053a043869160918640 3 11 (-113944985933378) box28022_7_gram1 box28022_7_gram6
private theorem box28022_7_gram0_checked : box28022_7_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_7_start = true :=
  Tree.checkToFrom_split_eq box28022_7_gram0_run box28022_7_gram0_left_eq box28022_7_gram0_right_eq box28022_7_gram1_checked box28022_7_gram6_checked

def box28022_7 : CoherenceTree 12 := .box box28022_7_gram0

theorem box28022_7_checked : box28022_7.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box28022_7_gram0)
    box28022_7_start_eq box28022_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
