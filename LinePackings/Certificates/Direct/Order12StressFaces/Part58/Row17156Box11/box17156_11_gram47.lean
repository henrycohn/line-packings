module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box11.Bounds

/-! # Gram checks for row 17156 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram1_right.bind (run row17156Orientation.signs 10 0x7362632132102130321021303210514221303210))).map Grid.toRows)
private def box17156_11_gram47_run0 : Option (Grid 12) := box17156_11_gram47_run0Rows.map Grid.ofRows
private theorem box17156_11_gram47_run0_eq : (box17156_11_gram1_right.bind (run row17156Orientation.signs 10 0x7362632132102130321021303210514221303210)) = box17156_11_gram47_run0 := by decide +kernel

private theorem box17156_11_gram47_run : box17156_11_gram1_right.bind (run row17156Orientation.signs 10 0x7362632132102130321021303210514221303210) = box17156_11_gram47_run0 :=
  box17156_11_gram47_run0_eq

private def box17156_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram47_run0 0 0 1 6 (-150000231178980) false).map Grid.toRows)
private def box17156_11_gram47_left : Option (Grid 12) := box17156_11_gram47_leftRows.map Grid.ofRows
private theorem box17156_11_gram47_left_eq : splitChild? row17156Orientation.signs box17156_11_gram47_run0 0 0 1 6 (-150000231178980) false = box17156_11_gram47_left := by decide +kernel

private def box17156_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram47_run0 0 0 1 6 (-150000231178980) true).map Grid.toRows)
private def box17156_11_gram47_right : Option (Grid 12) := box17156_11_gram47_rightRows.map Grid.ofRows
private theorem box17156_11_gram47_right_eq : splitChild? row17156Orientation.signs box17156_11_gram47_run0 0 0 1 6 (-150000231178980) true = box17156_11_gram47_right := by decide +kernel

private def box17156_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram47_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_11_gram48_run0 : Option (Grid 12) := box17156_11_gram48_run0Rows.map Grid.ofRows
private theorem box17156_11_gram48_run0_eq : (box17156_11_gram47_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_11_gram48_run0 := by decide +kernel

private theorem box17156_11_gram48_run : box17156_11_gram47_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_11_gram48_run0 :=
  box17156_11_gram48_run0_eq

def box17156_11_gram48 : Tree 12 := .close 1 0x6021
private theorem box17156_11_gram48_checked : box17156_11_gram48.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram48_run (by decide +kernel)

private theorem box17156_11_gram49_run : box17156_11_gram47_right.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram47_right :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram47_right

private def box17156_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram47_right 0 0 1 6 (-134461416325608) false).map Grid.toRows)
private def box17156_11_gram49_left : Option (Grid 12) := box17156_11_gram49_leftRows.map Grid.ofRows
private theorem box17156_11_gram49_left_eq : splitChild? row17156Orientation.signs box17156_11_gram47_right 0 0 1 6 (-134461416325608) false = box17156_11_gram49_left := by decide +kernel

private def box17156_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram47_right 0 0 1 6 (-134461416325608) true).map Grid.toRows)
private def box17156_11_gram49_right : Option (Grid 12) := box17156_11_gram49_rightRows.map Grid.ofRows
private theorem box17156_11_gram49_right_eq : splitChild? row17156Orientation.signs box17156_11_gram47_right 0 0 1 6 (-134461416325608) true = box17156_11_gram49_right := by decide +kernel

private def box17156_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram49_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_11_gram50_run0 : Option (Grid 12) := box17156_11_gram50_run0Rows.map Grid.ofRows
private theorem box17156_11_gram50_run0_eq : (box17156_11_gram49_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_11_gram50_run0 := by decide +kernel

private theorem box17156_11_gram50_run : box17156_11_gram49_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_11_gram50_run0 :=
  box17156_11_gram50_run0_eq

def box17156_11_gram50 : Tree 12 := .close 1 0x6021
private theorem box17156_11_gram50_checked : box17156_11_gram50.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram50_run (by decide +kernel)

private def box17156_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram49_right.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_11_gram51_run0 : Option (Grid 12) := box17156_11_gram51_run0Rows.map Grid.ofRows
private theorem box17156_11_gram51_run0_eq : (box17156_11_gram49_right.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_11_gram51_run0 := by decide +kernel

private theorem box17156_11_gram51_run : box17156_11_gram49_right.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_11_gram51_run0 :=
  box17156_11_gram51_run0_eq

private def box17156_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram51_run0 0 0 1 2 (92437140058704) false).map Grid.toRows)
private def box17156_11_gram51_left : Option (Grid 12) := box17156_11_gram51_leftRows.map Grid.ofRows
private theorem box17156_11_gram51_left_eq : splitChild? row17156Orientation.signs box17156_11_gram51_run0 0 0 1 2 (92437140058704) false = box17156_11_gram51_left := by decide +kernel

private def box17156_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram51_run0 0 0 1 2 (92437140058704) true).map Grid.toRows)
private def box17156_11_gram51_right : Option (Grid 12) := box17156_11_gram51_rightRows.map Grid.ofRows
private theorem box17156_11_gram51_right_eq : splitChild? row17156Orientation.signs box17156_11_gram51_run0 0 0 1 2 (92437140058704) true = box17156_11_gram51_right := by decide +kernel

private def box17156_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram51_left.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571a27182b5b2a4ba84a164716484a2a672813287a182a18571a2717421712082b5b2a4ba84a16484a2a67263728132703282a18571a27186218421732182b5b2a4a1647164a672743273a182a18571a271ba61a32182a7b1a6a1647164a672a572a642743287a1a271732071647064b24373627162743251326321432140213210))).map Grid.toRows)
private def box17156_11_gram52_run0 : Option (Grid 12) := box17156_11_gram52_run0Rows.map Grid.ofRows
private theorem box17156_11_gram52_run0_eq : (box17156_11_gram51_left.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571a27182b5b2a4ba84a164716484a2a672813287a182a18571a2717421712082b5b2a4ba84a16484a2a67263728132703282a18571a27186218421732182b5b2a4a1647164a672743273a182a18571a271ba61a32182a7b1a6a1647164a672a572a642743287a1a271732071647064b24373627162743251326321432140213210)) = box17156_11_gram52_run0 := by decide +kernel

private def box17156_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram52_run0.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571a27182b5b2a4ba84a164716484a2a672813287a182a18571a2717421712082b5b2a4ba84a16484a2a67263728132703282a18571a27186218421732182b5b2a4))).map Grid.toRows)
private def box17156_11_gram52_run32 : Option (Grid 12) := box17156_11_gram52_run32Rows.map Grid.ofRows
private theorem box17156_11_gram52_run32_eq : (box17156_11_gram52_run0.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571a27182b5b2a4ba84a164716484a2a672813287a182a18571a2717421712082b5b2a4ba84a16484a2a67263728132703282a18571a27186218421732182b5b2a4)) = box17156_11_gram52_run32 := by decide +kernel

private def box17156_11_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram52_run32.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571))).map Grid.toRows)
private def box17156_11_gram52_run64 : Option (Grid 12) := box17156_11_gram52_run64Rows.map Grid.ofRows
private theorem box17156_11_gram52_run64_eq : (box17156_11_gram52_run32.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571)) = box17156_11_gram52_run64 := by decide +kernel

private def box17156_11_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram52_run64.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a382))).map Grid.toRows)
private def box17156_11_gram52_run96 : Option (Grid 12) := box17156_11_gram52_run96Rows.map Grid.ofRows
private theorem box17156_11_gram52_run96_eq : (box17156_11_gram52_run64.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a382)) = box17156_11_gram52_run96 := by decide +kernel

private def box17156_11_gram52_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram52_run96.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571))).map Grid.toRows)
private def box17156_11_gram52_run128 : Option (Grid 12) := box17156_11_gram52_run128Rows.map Grid.ofRows
private theorem box17156_11_gram52_run128_eq : (box17156_11_gram52_run96.bind (run row17156Orientation.signs 32 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571)) = box17156_11_gram52_run128 := by decide +kernel

private def box17156_11_gram52_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram52_run128.bind (run row17156Orientation.signs 2 0x21a771a5))).map Grid.toRows)
private def box17156_11_gram52_run160 : Option (Grid 12) := box17156_11_gram52_run160Rows.map Grid.ofRows
private theorem box17156_11_gram52_run160_eq : (box17156_11_gram52_run128.bind (run row17156Orientation.signs 2 0x21a771a5)) = box17156_11_gram52_run160 := by decide +kernel

private theorem box17156_11_gram52_run : box17156_11_gram51_left.bind (run row17156Orientation.signs 162 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571a27182b5b2a4ba84a164716484a2a672813287a182a18571a2717421712082b5b2a4ba84a16484a2a67263728132703282a18571a27186218421732182b5b2a4a1647164a672743273a182a18571a271ba61a32182a7b1a6a1647164a672a572a642743287a1a271732071647064b24373627162743251326321432140213210) = box17156_11_gram52_run160 :=
  run_from_eq row17156Orientation.signs 32 130 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571a27182b5b2a4ba84a164716484a2a672813287a182a18571a2717421712082b5b2a4ba84a16484a2a67263728132703282a18571a27186218421732182b5b2a4a1647164a672743273a182a18571a271ba61a32182a7b1a6a1647164a672a572a642743287a1a271732071647064b24373627162743251326321432140213210 box17156_11_gram52_run0_eq (run_from_eq row17156Orientation.signs 32 98 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571a27182b5b2a4ba84a164716484a2a672813287a182a18571a2717421712082b5b2a4ba84a16484a2a67263728132703282a18571a27186218421732182b5b2a4 box17156_11_gram52_run32_eq (run_from_eq row17156Orientation.signs 32 66 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571 box17156_11_gram52_run64_eq (run_from_eq row17156Orientation.signs 32 34 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a382 box17156_11_gram52_run96_eq (run_from_eq row17156Orientation.signs 32 2 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571 box17156_11_gram52_run128_eq (box17156_11_gram52_run160_eq)))))

def box17156_11_gram52 : Tree 12 := .close 162 0x21a771a5a295a175a1b4b154928351a254325132a9719871a571a5b85187b1a682b5b263916353a28571a52163b9a5b8b3a89187b9758762b7328132513287a1a6818571a2718271b7a882b5b2a4ba84a16484a253a2a382a67287628132513287a19871a5718571a2718271b960a5b8b3a89187518782b5b2a471648693a98353a2a38263726072b062813287a186a182a19871a5718571a2717421a32173217021a5b8518782b571649163813287a182a18571742182b5b7a4b2a4813287a182a18571a27182b5b2a4ba84a164716484a2a672813287a182a18571a2717421712082b5b2a4ba84a16484a2a67263728132703282a18571a27186218421732182b5b2a4a1647164a672743273a182a18571a271ba61a32182a7b1a6a1647164a672a572a642743287a1a271732071647064b24373627162743251326321432140213210
private theorem box17156_11_gram52_checked : box17156_11_gram52.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram52_run (by decide +kernel)

private def box17156_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram51_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_11_gram53_run0 : Option (Grid 12) := box17156_11_gram53_run0Rows.map Grid.ofRows
private theorem box17156_11_gram53_run0_eq : (box17156_11_gram51_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_11_gram53_run0 := by decide +kernel

private theorem box17156_11_gram53_run : box17156_11_gram51_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_11_gram53_run0 :=
  box17156_11_gram53_run0_eq

def box17156_11_gram53 : Tree 12 := .close 1 0x6021
private theorem box17156_11_gram53_checked : box17156_11_gram53.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram53_run (by decide +kernel)

def box17156_11_gram51 : Tree 12 := .split 2 0xa276a641 1 2 (92437140058704) box17156_11_gram52 box17156_11_gram53
private theorem box17156_11_gram51_checked : box17156_11_gram51.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram51_run box17156_11_gram51_left_eq box17156_11_gram51_right_eq box17156_11_gram52_checked box17156_11_gram53_checked

def box17156_11_gram49 : Tree 12 := .split 0 0x0 1 6 (-134461416325608) box17156_11_gram50 box17156_11_gram51
private theorem box17156_11_gram49_checked : box17156_11_gram49.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram49_run box17156_11_gram49_left_eq box17156_11_gram49_right_eq box17156_11_gram50_checked box17156_11_gram51_checked

def box17156_11_gram47 : Tree 12 := .split 10 0x7362632132102130321021303210514221303210 1 6 (-150000231178980) box17156_11_gram48 box17156_11_gram49
theorem box17156_11_gram47_checked : box17156_11_gram47.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram47_run box17156_11_gram47_left_eq box17156_11_gram47_right_eq box17156_11_gram48_checked box17156_11_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
