module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram386_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_18_gram387_run0 : Option (Grid 12) := box27686_18_gram387_run0Rows.map Grid.ofRows
private theorem box27686_18_gram387_run0_eq : (box27686_18_gram386_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_18_gram387_run0 := by decide +kernel

private theorem box27686_18_gram387_run : box27686_18_gram386_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_18_gram387_run0 :=
  box27686_18_gram387_run0_eq

private def box27686_18_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram387_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram387_left : Option (Grid 12) := box27686_18_gram387_leftRows.map Grid.ofRows
private theorem box27686_18_gram387_left_eq : splitChild? row27686Orientation.signs box27686_18_gram387_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram387_left := by decide +kernel

private def box27686_18_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram387_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram387_right : Option (Grid 12) := box27686_18_gram387_rightRows.map Grid.ofRows
private theorem box27686_18_gram387_right_eq : splitChild? row27686Orientation.signs box27686_18_gram387_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram387_right := by decide +kernel

private def box27686_18_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram387_left.bind (run row27686Orientation.signs 17 0x632032102173605221303210527321733210217350312130321075a3217353712130))).map Grid.toRows)
private def box27686_18_gram388_run0 : Option (Grid 12) := box27686_18_gram388_run0Rows.map Grid.ofRows
private theorem box27686_18_gram388_run0_eq : (box27686_18_gram387_left.bind (run row27686Orientation.signs 17 0x632032102173605221303210527321733210217350312130321075a3217353712130)) = box27686_18_gram388_run0 := by decide +kernel

private theorem box27686_18_gram388_run : box27686_18_gram387_left.bind (run row27686Orientation.signs 17 0x632032102173605221303210527321733210217350312130321075a3217353712130) = box27686_18_gram388_run0 :=
  box27686_18_gram388_run0_eq

private def box27686_18_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram388_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram388_left : Option (Grid 12) := box27686_18_gram388_leftRows.map Grid.ofRows
private theorem box27686_18_gram388_left_eq : splitChild? row27686Orientation.signs box27686_18_gram388_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram388_left := by decide +kernel

private def box27686_18_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram388_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram388_right : Option (Grid 12) := box27686_18_gram388_rightRows.map Grid.ofRows
private theorem box27686_18_gram388_right_eq : splitChild? row27686Orientation.signs box27686_18_gram388_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram388_right := by decide +kernel

private def box27686_18_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram388_left.bind (run row27686Orientation.signs 32 0x763232102173635221303210213032105273217398715031a94097409140213032102173904353719741a04140312130321087a375a32173a073914375a1a471a371437170312130))).map Grid.toRows)
private def box27686_18_gram389_run0 : Option (Grid 12) := box27686_18_gram389_run0Rows.map Grid.ofRows
private theorem box27686_18_gram389_run0_eq : (box27686_18_gram388_left.bind (run row27686Orientation.signs 32 0x763232102173635221303210213032105273217398715031a94097409140213032102173904353719741a04140312130321087a375a32173a073914375a1a471a371437170312130)) = box27686_18_gram389_run0 := by decide +kernel

private def box27686_18_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram389_run0.bind (run row27686Orientation.signs 4 0x7632321021736352))).map Grid.toRows)
private def box27686_18_gram389_run32 : Option (Grid 12) := box27686_18_gram389_run32Rows.map Grid.ofRows
private theorem box27686_18_gram389_run32_eq : (box27686_18_gram389_run0.bind (run row27686Orientation.signs 4 0x7632321021736352)) = box27686_18_gram389_run32 := by decide +kernel

private theorem box27686_18_gram389_run : box27686_18_gram388_left.bind (run row27686Orientation.signs 36 0x763232102173635221303210213032105273217398715031a94097409140213032102173904353719741a04140312130321087a375a32173a073914375a1a471a371437170312130) = box27686_18_gram389_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x763232102173635221303210213032105273217398715031a94097409140213032102173904353719741a04140312130321087a375a32173a073914375a1a471a371437170312130 box27686_18_gram389_run0_eq (box27686_18_gram389_run32_eq)

private def box27686_18_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram389_run32 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram389_left : Option (Grid 12) := box27686_18_gram389_leftRows.map Grid.ofRows
private theorem box27686_18_gram389_left_eq : splitChild? row27686Orientation.signs box27686_18_gram389_run32 0 0 1 10 (126806222895172) false = box27686_18_gram389_left := by decide +kernel

private def box27686_18_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram389_run32 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram389_right : Option (Grid 12) := box27686_18_gram389_rightRows.map Grid.ofRows
private theorem box27686_18_gram389_right_eq : splitChild? row27686Orientation.signs box27686_18_gram389_run32 0 0 1 10 (126806222895172) true = box27686_18_gram389_right := by decide +kernel

private def box27686_18_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram389_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696737692635276329671862186b963b9b39861a592a382a3a9839783987382735273a65376929672635253718741a341a94097a387a392a38493a983a273527375a1a471a371))).map Grid.toRows)
private def box27686_18_gram390_run0 : Option (Grid 12) := box27686_18_gram390_run0Rows.map Grid.ofRows
private theorem box27686_18_gram390_run0_eq : (box27686_18_gram389_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696737692635276329671862186b963b9b39861a592a382a3a9839783987382735273a65376929672635253718741a341a94097a387a392a38493a983a273527375a1a471a371)) = box27686_18_gram390_run0 := by decide +kernel

private def box27686_18_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram390_run0.bind (run row27686Orientation.signs 6 0x63b8b39898b6967376926352))).map Grid.toRows)
private def box27686_18_gram390_run32 : Option (Grid 12) := box27686_18_gram390_run32Rows.map Grid.ofRows
private theorem box27686_18_gram390_run32_eq : (box27686_18_gram390_run0.bind (run row27686Orientation.signs 6 0x63b8b39898b6967376926352)) = box27686_18_gram390_run32 := by decide +kernel

private theorem box27686_18_gram390_run : box27686_18_gram389_left.bind (run row27686Orientation.signs 38 0x63b8b39898b696737692635276329671862186b963b9b39861a592a382a3a9839783987382735273a65376929672635253718741a341a94097a387a392a38493a983a273527375a1a471a371) = box27686_18_gram390_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b8b39898b696737692635276329671862186b963b9b39861a592a382a3a9839783987382735273a65376929672635253718741a341a94097a387a392a38493a983a273527375a1a471a371 box27686_18_gram390_run0_eq (box27686_18_gram390_run32_eq)

def box27686_18_gram390 : Tree 12 := .close 38 0x63b8b39898b696737692635276329671862186b963b9b39861a592a382a3a9839783987382735273a65376929672635253718741a341a94097a387a392a38493a983a273527375a1a471a371
private theorem box27686_18_gram390_checked : box27686_18_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram389_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram390_run (by decide +kernel)

private def box27686_18_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram389_right.bind (run row27686Orientation.signs 16 0x8741a940961061a5a653635260528471a041504187a38493527375a1a471a371))).map Grid.toRows)
private def box27686_18_gram391_run0 : Option (Grid 12) := box27686_18_gram391_run0Rows.map Grid.ofRows
private theorem box27686_18_gram391_run0_eq : (box27686_18_gram389_right.bind (run row27686Orientation.signs 16 0x8741a940961061a5a653635260528471a041504187a38493527375a1a471a371)) = box27686_18_gram391_run0 := by decide +kernel

private theorem box27686_18_gram391_run : box27686_18_gram389_right.bind (run row27686Orientation.signs 16 0x8741a940961061a5a653635260528471a041504187a38493527375a1a471a371) = box27686_18_gram391_run0 :=
  box27686_18_gram391_run0_eq

private def box27686_18_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram391_run0 0 0 3 7 (-24925219202315) false).map Grid.toRows)
private def box27686_18_gram391_left : Option (Grid 12) := box27686_18_gram391_leftRows.map Grid.ofRows
private theorem box27686_18_gram391_left_eq : splitChild? row27686Orientation.signs box27686_18_gram391_run0 0 0 3 7 (-24925219202315) false = box27686_18_gram391_left := by decide +kernel

private def box27686_18_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram391_run0 0 0 3 7 (-24925219202315) true).map Grid.toRows)
private def box27686_18_gram391_right : Option (Grid 12) := box27686_18_gram391_rightRows.map Grid.ofRows
private theorem box27686_18_gram391_right_eq : splitChild? row27686Orientation.signs box27686_18_gram391_run0 0 0 3 7 (-24925219202315) true = box27686_18_gram391_right := by decide +kernel

private def box27686_18_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram391_left.bind (run row27686Orientation.signs 32 0x9562965296b8529692a3987396739573769263527632637196218621974021309610321086b992a3a9839873a27382735273217391439043a3715371437197317031))).map Grid.toRows)
private def box27686_18_gram392_run0 : Option (Grid 12) := box27686_18_gram392_run0Rows.map Grid.ofRows
private theorem box27686_18_gram392_run0_eq : (box27686_18_gram391_left.bind (run row27686Orientation.signs 32 0x9562965296b8529692a3987396739573769263527632637196218621974021309610321086b992a3a9839873a27382735273217391439043a3715371437197317031)) = box27686_18_gram392_run0 := by decide +kernel

private def box27686_18_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram392_run0.bind (run row27686Orientation.signs 1 0x9562))).map Grid.toRows)
private def box27686_18_gram392_run32 : Option (Grid 12) := box27686_18_gram392_run32Rows.map Grid.ofRows
private theorem box27686_18_gram392_run32_eq : (box27686_18_gram392_run0.bind (run row27686Orientation.signs 1 0x9562)) = box27686_18_gram392_run32 := by decide +kernel

private theorem box27686_18_gram392_run : box27686_18_gram391_left.bind (run row27686Orientation.signs 33 0x9562965296b8529692a3987396739573769263527632637196218621974021309610321086b992a3a9839873a27382735273217391439043a3715371437197317031) = box27686_18_gram392_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x9562965296b8529692a3987396739573769263527632637196218621974021309610321086b992a3a9839873a27382735273217391439043a3715371437197317031 box27686_18_gram392_run0_eq (box27686_18_gram392_run32_eq)

def box27686_18_gram392 : Tree 12 := .close 33 0x9562965296b8529692a3987396739573769263527632637196218621974021309610321086b992a3a9839873a27382735273217391439043a3715371437197317031
private theorem box27686_18_gram392_checked : box27686_18_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram392_run (by decide +kernel)

private def box27686_18_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram391_right.bind (run row27686Orientation.signs 32 0x956296a1a961a651a6906190961096b861a592a398739573a27352739173a6536352605253718621a94097402130321086b961a587a375a390a3a9839873827352732173a073a653a3717031))).map Grid.toRows)
private def box27686_18_gram393_run0 : Option (Grid 12) := box27686_18_gram393_run0Rows.map Grid.ofRows
private theorem box27686_18_gram393_run0_eq : (box27686_18_gram391_right.bind (run row27686Orientation.signs 32 0x956296a1a961a651a6906190961096b861a592a398739573a27352739173a6536352605253718621a94097402130321086b961a587a375a390a3a9839873827352732173a073a653a3717031)) = box27686_18_gram393_run0 := by decide +kernel

private def box27686_18_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram393_run0.bind (run row27686Orientation.signs 6 0x956296a1a961a651a6906190))).map Grid.toRows)
private def box27686_18_gram393_run32 : Option (Grid 12) := box27686_18_gram393_run32Rows.map Grid.ofRows
private theorem box27686_18_gram393_run32_eq : (box27686_18_gram393_run0.bind (run row27686Orientation.signs 6 0x956296a1a961a651a6906190)) = box27686_18_gram393_run32 := by decide +kernel

private theorem box27686_18_gram393_run : box27686_18_gram391_right.bind (run row27686Orientation.signs 38 0x956296a1a961a651a6906190961096b861a592a398739573a27352739173a6536352605253718621a94097402130321086b961a587a375a390a3a9839873827352732173a073a653a3717031) = box27686_18_gram393_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x956296a1a961a651a6906190961096b861a592a398739573a27352739173a6536352605253718621a94097402130321086b961a587a375a390a3a9839873827352732173a073a653a3717031 box27686_18_gram393_run0_eq (box27686_18_gram393_run32_eq)

def box27686_18_gram393 : Tree 12 := .close 38 0x956296a1a961a651a6906190961096b861a592a398739573a27352739173a6536352605253718621a94097402130321086b961a587a375a390a3a9839873827352732173a073a653a3717031
private theorem box27686_18_gram393_checked : box27686_18_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram391_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram393_run (by decide +kernel)

def box27686_18_gram391 : Tree 12 := .split 16 0x8741a940961061a5a653635260528471a041504187a38493527375a1a471a371 3 7 (-24925219202315) box27686_18_gram392 box27686_18_gram393
private theorem box27686_18_gram391_checked : box27686_18_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram389_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram391_run box27686_18_gram391_left_eq box27686_18_gram391_right_eq box27686_18_gram392_checked box27686_18_gram393_checked

def box27686_18_gram389 : Tree 12 := .split 36 0x763232102173635221303210213032105273217398715031a94097409140213032102173904353719741a04140312130321087a375a32173a073914375a1a471a371437170312130 1 10 (126806222895172) box27686_18_gram390 box27686_18_gram391
private theorem box27686_18_gram389_checked : box27686_18_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram388_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram389_run box27686_18_gram389_left_eq box27686_18_gram389_right_eq box27686_18_gram390_checked box27686_18_gram391_checked

private def box27686_18_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram388_right.bind (run row27686Orientation.signs 32 0x21732130321061a521736352a6212130321061a5a2732173213032102173537191402130321075a352732173a6539043635253719741983140312130321052732173a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_18_gram394_run0 : Option (Grid 12) := box27686_18_gram394_run0Rows.map Grid.ofRows
private theorem box27686_18_gram394_run0_eq : (box27686_18_gram388_right.bind (run row27686Orientation.signs 32 0x21732130321061a521736352a6212130321061a5a2732173213032102173537191402130321075a352732173a6539043635253719741983140312130321052732173a073914375a1a471a37143717031)) = box27686_18_gram394_run0 := by decide +kernel

private def box27686_18_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram394_run0.bind (run row27686Orientation.signs 8 0x21732130321061a521736352a6212130))).map Grid.toRows)
private def box27686_18_gram394_run32 : Option (Grid 12) := box27686_18_gram394_run32Rows.map Grid.ofRows
private theorem box27686_18_gram394_run32_eq : (box27686_18_gram394_run0.bind (run row27686Orientation.signs 8 0x21732130321061a521736352a6212130)) = box27686_18_gram394_run32 := by decide +kernel

private theorem box27686_18_gram394_run : box27686_18_gram388_right.bind (run row27686Orientation.signs 40 0x21732130321061a521736352a6212130321061a5a2732173213032102173537191402130321075a352732173a6539043635253719741983140312130321052732173a073914375a1a471a37143717031) = box27686_18_gram394_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21732130321061a521736352a6212130321061a5a2732173213032102173537191402130321075a352732173a6539043635253719741983140312130321052732173a073914375a1a471a37143717031 box27686_18_gram394_run0_eq (box27686_18_gram394_run32_eq)

private def box27686_18_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram394_run32 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram394_left : Option (Grid 12) := box27686_18_gram394_leftRows.map Grid.ofRows
private theorem box27686_18_gram394_left_eq : splitChild? row27686Orientation.signs box27686_18_gram394_run32 0 0 1 10 (126806222895172) false = box27686_18_gram394_left := by decide +kernel

private def box27686_18_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram394_run32 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram394_right : Option (Grid 12) := box27686_18_gram394_rightRows.map Grid.ofRows
private theorem box27686_18_gram394_right_eq : splitChild? row27686Orientation.signs box27686_18_gram394_run32 0 0 1 10 (126806222895172) true = box27686_18_gram394_right := by decide +kernel

private def box27686_18_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram394_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839562a6216321a9409840961061a592a3a693a983a2735273807395436072635276329671847154715371a04176216321a94061a587a375a38493527376a275a1a471a371a041a621))).map Grid.toRows)
private def box27686_18_gram395_run0 : Option (Grid 12) := box27686_18_gram395_run0Rows.map Grid.ofRows
private theorem box27686_18_gram395_run0_eq : (box27686_18_gram394_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839562a6216321a9409840961061a592a3a693a983a2735273807395436072635276329671847154715371a04176216321a94061a587a375a38493527376a275a1a471a371a041a621)) = box27686_18_gram395_run0 := by decide +kernel

private def box27686_18_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram395_run0.bind (run row27686Orientation.signs 9 0x529696a592a3a693a9839562a6216321a940))).map Grid.toRows)
private def box27686_18_gram395_run32 : Option (Grid 12) := box27686_18_gram395_run32Rows.map Grid.ofRows
private theorem box27686_18_gram395_run32_eq : (box27686_18_gram395_run0.bind (run row27686Orientation.signs 9 0x529696a592a3a693a9839562a6216321a940)) = box27686_18_gram395_run32 := by decide +kernel

private theorem box27686_18_gram395_run : box27686_18_gram394_left.bind (run row27686Orientation.signs 41 0x529696a592a3a693a9839562a6216321a9409840961061a592a3a693a983a2735273807395436072635276329671847154715371a04176216321a94061a587a375a38493527376a275a1a471a371a041a621) = box27686_18_gram395_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x529696a592a3a693a9839562a6216321a9409840961061a592a3a693a983a2735273807395436072635276329671847154715371a04176216321a94061a587a375a38493527376a275a1a471a371a041a621 box27686_18_gram395_run0_eq (box27686_18_gram395_run32_eq)

def box27686_18_gram395 : Tree 12 := .close 41 0x529696a592a3a693a9839562a6216321a9409840961061a592a3a693a983a2735273807395436072635276329671847154715371a04176216321a94061a587a375a38493527376a275a1a471a371a041a621
private theorem box27686_18_gram395_checked : box27686_18_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram394_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram395_run (by decide +kernel)

private def box27686_18_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram394_right.bind (run row27686Orientation.signs 30 0xa971a9619761a6217621a940961061a5a69363526052a041a9409610321061a552732173507376536072763275a1a471a371a041a621632121303210))).map Grid.toRows)
private def box27686_18_gram396_run0 : Option (Grid 12) := box27686_18_gram396_run0Rows.map Grid.ofRows
private theorem box27686_18_gram396_run0_eq : (box27686_18_gram394_right.bind (run row27686Orientation.signs 30 0xa971a9619761a6217621a940961061a5a69363526052a041a9409610321061a552732173507376536072763275a1a471a371a041a621632121303210)) = box27686_18_gram396_run0 := by decide +kernel

private theorem box27686_18_gram396_run : box27686_18_gram394_right.bind (run row27686Orientation.signs 30 0xa971a9619761a6217621a940961061a5a69363526052a041a9409610321061a552732173507376536072763275a1a471a371a041a621632121303210) = box27686_18_gram396_run0 :=
  box27686_18_gram396_run0_eq

def box27686_18_gram396 : Tree 12 := .close 30 0xa971a9619761a6217621a940961061a5a69363526052a041a9409610321061a552732173507376536072763275a1a471a371a041a621632121303210
private theorem box27686_18_gram396_checked : box27686_18_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram394_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram396_run (by decide +kernel)

def box27686_18_gram394 : Tree 12 := .split 40 0x21732130321061a521736352a6212130321061a5a2732173213032102173537191402130321075a352732173a6539043635253719741983140312130321052732173a073914375a1a471a37143717031 1 10 (126806222895172) box27686_18_gram395 box27686_18_gram396
private theorem box27686_18_gram394_checked : box27686_18_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram388_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram394_run box27686_18_gram394_left_eq box27686_18_gram394_right_eq box27686_18_gram395_checked box27686_18_gram396_checked

def box27686_18_gram388 : Tree 12 := .split 17 0x632032102173605221303210527321733210217350312130321075a3217353712130 1 7 (-80811193547058) box27686_18_gram389 box27686_18_gram394
private theorem box27686_18_gram388_checked : box27686_18_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram387_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram388_run box27686_18_gram388_left_eq box27686_18_gram388_right_eq box27686_18_gram389_checked box27686_18_gram394_checked

private def box27686_18_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram387_right.bind (run row27686Orientation.signs 4 0x2173321021732130))).map Grid.toRows)
private def box27686_18_gram397_run0 : Option (Grid 12) := box27686_18_gram397_run0Rows.map Grid.ofRows
private theorem box27686_18_gram397_run0_eq : (box27686_18_gram387_right.bind (run row27686Orientation.signs 4 0x2173321021732130)) = box27686_18_gram397_run0 := by decide +kernel

private theorem box27686_18_gram397_run : box27686_18_gram387_right.bind (run row27686Orientation.signs 4 0x2173321021732130) = box27686_18_gram397_run0 :=
  box27686_18_gram397_run0_eq

private def box27686_18_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram397_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram397_left : Option (Grid 12) := box27686_18_gram397_leftRows.map Grid.ofRows
private theorem box27686_18_gram397_left_eq : splitChild? row27686Orientation.signs box27686_18_gram397_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram397_left := by decide +kernel

private def box27686_18_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram397_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram397_right : Option (Grid 12) := box27686_18_gram397_rightRows.map Grid.ofRows
private theorem box27686_18_gram397_right_eq : splitChild? row27686Orientation.signs box27686_18_gram397_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram397_right := by decide +kernel

private def box27686_18_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram397_left.bind (run row27686Orientation.signs 32 0x8493984032108493217398402130321084938091645197415031a94098409140213063203210849321738073615260528471547153719831843150314031321087a375a352732173a073914375a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_18_gram398_run0 : Option (Grid 12) := box27686_18_gram398_run0Rows.map Grid.ofRows
private theorem box27686_18_gram398_run0_eq : (box27686_18_gram397_left.bind (run row27686Orientation.signs 32 0x8493984032108493217398402130321084938091645197415031a94098409140213063203210849321738073615260528471547153719831843150314031321087a375a352732173a073914375a1a471a37153714371703121303210)) = box27686_18_gram398_run0 := by decide +kernel

private def box27686_18_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram398_run0.bind (run row27686Orientation.signs 14 0x8493984032108493217398402130321084938091645197415031a940))).map Grid.toRows)
private def box27686_18_gram398_run32 : Option (Grid 12) := box27686_18_gram398_run32Rows.map Grid.ofRows
private theorem box27686_18_gram398_run32_eq : (box27686_18_gram398_run0.bind (run row27686Orientation.signs 14 0x8493984032108493217398402130321084938091645197415031a940)) = box27686_18_gram398_run32 := by decide +kernel

private theorem box27686_18_gram398_run : box27686_18_gram397_left.bind (run row27686Orientation.signs 46 0x8493984032108493217398402130321084938091645197415031a94098409140213063203210849321738073615260528471547153719831843150314031321087a375a352732173a073914375a1a471a37153714371703121303210) = box27686_18_gram398_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8493984032108493217398402130321084938091645197415031a94098409140213063203210849321738073615260528471547153719831843150314031321087a375a352732173a073914375a1a471a37153714371703121303210 box27686_18_gram398_run0_eq (box27686_18_gram398_run32_eq)

private def box27686_18_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram398_run32 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram398_left : Option (Grid 12) := box27686_18_gram398_leftRows.map Grid.ofRows
private theorem box27686_18_gram398_left_eq : splitChild? row27686Orientation.signs box27686_18_gram398_run32 0 0 1 10 (126806222895172) false = box27686_18_gram398_left := by decide +kernel

private def box27686_18_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram398_run32 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram398_right : Option (Grid 12) := box27686_18_gram398_rightRows.map Grid.ofRows
private theorem box27686_18_gram398_right_eq : splitChild? row27686Orientation.signs box27686_18_gram398_run32 0 0 1 10 (126806222895172) true = box27686_18_gram398_right := by decide +kernel

private def box27686_18_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram398_left.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a690619086b960a996b861a5a675917498a39783987382738173a65363526052763287a196a18741504150318621a94061a5917490a3a98397839873827352738173a653635253718741a0419740a67587a390a38493a983527375a1a471a3719840))).map Grid.toRows)
private def box27686_18_gram399_run0 : Option (Grid 12) := box27686_18_gram399_run0Rows.map Grid.ofRows
private theorem box27686_18_gram399_run0_eq : (box27686_18_gram398_left.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a690619086b960a996b861a5a675917498a39783987382738173a65363526052763287a196a18741504150318621a94061a5917490a3a98397839873827352738173a653635253718741a0419740a67587a390a38493a983527375a1a471a3719840)) = box27686_18_gram399_run0 := by decide +kernel

private def box27686_18_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram399_run0.bind (run row27686Orientation.signs 23 0xa691a6819681a961a6518621a690619086b960a996b861a5a675917498a39783987382738173a653635260527632))).map Grid.toRows)
private def box27686_18_gram399_run32 : Option (Grid 12) := box27686_18_gram399_run32Rows.map Grid.ofRows
private theorem box27686_18_gram399_run32_eq : (box27686_18_gram399_run0.bind (run row27686Orientation.signs 23 0xa691a6819681a961a6518621a690619086b960a996b861a5a675917498a39783987382738173a653635260527632)) = box27686_18_gram399_run32 := by decide +kernel

private theorem box27686_18_gram399_run : box27686_18_gram398_left.bind (run row27686Orientation.signs 55 0xa691a6819681a961a6518621a690619086b960a996b861a5a675917498a39783987382738173a65363526052763287a196a18741504150318621a94061a5917490a3a98397839873827352738173a653635253718741a0419740a67587a390a38493a983527375a1a471a3719840) = box27686_18_gram399_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa691a6819681a961a6518621a690619086b960a996b861a5a675917498a39783987382738173a65363526052763287a196a18741504150318621a94061a5917490a3a98397839873827352738173a653635253718741a0419740a67587a390a38493a983527375a1a471a3719840 box27686_18_gram399_run0_eq (box27686_18_gram399_run32_eq)

def box27686_18_gram399 : Tree 12 := .close 55 0xa691a6819681a961a6518621a690619086b960a996b861a5a675917498a39783987382738173a65363526052763287a196a18741504150318621a94061a5917490a3a98397839873827352738173a653635253718741a0419740a67587a390a38493a983527375a1a471a3719840
private theorem box27686_18_gram399_checked : box27686_18_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram398_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram399_run (by decide +kernel)

private def box27686_18_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram398_right.bind (run row27686Orientation.signs 17 0x8741a94090a38493a983984063526052847187a380a35273507375a1a471a371a041))).map Grid.toRows)
private def box27686_18_gram400_run0 : Option (Grid 12) := box27686_18_gram400_run0Rows.map Grid.ofRows
private theorem box27686_18_gram400_run0_eq : (box27686_18_gram398_right.bind (run row27686Orientation.signs 17 0x8741a94090a38493a983984063526052847187a380a35273507375a1a471a371a041)) = box27686_18_gram400_run0 := by decide +kernel

private theorem box27686_18_gram400_run : box27686_18_gram398_right.bind (run row27686Orientation.signs 17 0x8741a94090a38493a983984063526052847187a380a35273507375a1a471a371a041) = box27686_18_gram400_run0 :=
  box27686_18_gram400_run0_eq

private def box27686_18_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram400_run0 0 0 3 7 (-13016360563511) false).map Grid.toRows)
private def box27686_18_gram400_left : Option (Grid 12) := box27686_18_gram400_leftRows.map Grid.ofRows
private theorem box27686_18_gram400_left_eq : splitChild? row27686Orientation.signs box27686_18_gram400_run0 0 0 3 7 (-13016360563511) false = box27686_18_gram400_left := by decide +kernel

private def box27686_18_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram400_run0 0 0 3 7 (-13016360563511) true).map Grid.toRows)
private def box27686_18_gram400_right : Option (Grid 12) := box27686_18_gram400_rightRows.map Grid.ofRows
private theorem box27686_18_gram400_right_eq : splitChild? row27686Orientation.signs box27686_18_gram400_run0 0 0 3 7 (-13016360563511) true = box27686_18_gram400_right := by decide +kernel

private def box27686_18_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram400_left.bind (run row27686Orientation.signs 32 0x956296a1a691a961a651a6906190961096b861a592a398739573a2735273a6536352605250318621a94097409140321086b961a598738273527381732173a653635253718741a041403132709740961061a587a375a390a38493a9835273a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram401_run0 : Option (Grid 12) := box27686_18_gram401_run0Rows.map Grid.ofRows
private theorem box27686_18_gram401_run0_eq : (box27686_18_gram400_left.bind (run row27686Orientation.signs 32 0x956296a1a691a961a651a6906190961096b861a592a398739573a2735273a6536352605250318621a94097409140321086b961a598738273527381732173a653635253718741a041403132709740961061a587a375a390a38493a9835273a65391436352a3715371437170313270)) = box27686_18_gram401_run0 := by decide +kernel

private def box27686_18_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram401_run0.bind (run row27686Orientation.signs 23 0x956296a1a691a961a651a6906190961096b861a592a398739573a2735273a6536352605250318621a94097409140))).map Grid.toRows)
private def box27686_18_gram401_run32 : Option (Grid 12) := box27686_18_gram401_run32Rows.map Grid.ofRows
private theorem box27686_18_gram401_run32_eq : (box27686_18_gram401_run0.bind (run row27686Orientation.signs 23 0x956296a1a691a961a651a6906190961096b861a592a398739573a2735273a6536352605250318621a94097409140)) = box27686_18_gram401_run32 := by decide +kernel

private theorem box27686_18_gram401_run : box27686_18_gram400_left.bind (run row27686Orientation.signs 55 0x956296a1a691a961a651a6906190961096b861a592a398739573a2735273a6536352605250318621a94097409140321086b961a598738273527381732173a653635253718741a041403132709740961061a587a375a390a38493a9835273a65391436352a3715371437170313270) = box27686_18_gram401_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x956296a1a691a961a651a6906190961096b861a592a398739573a2735273a6536352605250318621a94097409140321086b961a598738273527381732173a653635253718741a041403132709740961061a587a375a390a38493a9835273a65391436352a3715371437170313270 box27686_18_gram401_run0_eq (box27686_18_gram401_run32_eq)

def box27686_18_gram401 : Tree 12 := .close 55 0x956296a1a691a961a651a6906190961096b861a592a398739573a2735273a6536352605250318621a94097409140321086b961a598738273527381732173a653635253718741a041403132709740961061a587a375a390a38493a9835273a65391436352a3715371437170313270
private theorem box27686_18_gram401_checked : box27686_18_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram400_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram401_run (by decide +kernel)

private def box27686_18_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram400_right.bind (run row27686Orientation.signs 32 0x6041649061906450961060a996b8a67590a3605276329671a05150318621a940321086b961a59783987382735273817321735073a65376926352763254715371a05132709740961061a597a387a375a392a390a3a983a2735273a0735073a653a3717031))).map Grid.toRows)
private def box27686_18_gram402_run0 : Option (Grid 12) := box27686_18_gram402_run0Rows.map Grid.ofRows
private theorem box27686_18_gram402_run0_eq : (box27686_18_gram400_right.bind (run row27686Orientation.signs 32 0x6041649061906450961060a996b8a67590a3605276329671a05150318621a940321086b961a59783987382735273817321735073a65376926352763254715371a05132709740961061a597a387a375a392a390a3a983a2735273a0735073a653a3717031)) = box27686_18_gram402_run0 := by decide +kernel

private def box27686_18_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram402_run0.bind (run row27686Orientation.signs 18 0x6041649061906450961060a996b8a67590a3605276329671a05150318621a940321086b9))).map Grid.toRows)
private def box27686_18_gram402_run32 : Option (Grid 12) := box27686_18_gram402_run32Rows.map Grid.ofRows
private theorem box27686_18_gram402_run32_eq : (box27686_18_gram402_run0.bind (run row27686Orientation.signs 18 0x6041649061906450961060a996b8a67590a3605276329671a05150318621a940321086b9)) = box27686_18_gram402_run32 := by decide +kernel

private theorem box27686_18_gram402_run : box27686_18_gram400_right.bind (run row27686Orientation.signs 50 0x6041649061906450961060a996b8a67590a3605276329671a05150318621a940321086b961a59783987382735273817321735073a65376926352763254715371a05132709740961061a597a387a375a392a390a3a983a2735273a0735073a653a3717031) = box27686_18_gram402_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x6041649061906450961060a996b8a67590a3605276329671a05150318621a940321086b961a59783987382735273817321735073a65376926352763254715371a05132709740961061a597a387a375a392a390a3a983a2735273a0735073a653a3717031 box27686_18_gram402_run0_eq (box27686_18_gram402_run32_eq)

def box27686_18_gram402 : Tree 12 := .close 50 0x6041649061906450961060a996b8a67590a3605276329671a05150318621a940321086b961a59783987382735273817321735073a65376926352763254715371a05132709740961061a597a387a375a392a390a3a983a2735273a0735073a653a3717031
private theorem box27686_18_gram402_checked : box27686_18_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram400_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram402_run (by decide +kernel)

def box27686_18_gram400 : Tree 12 := .split 17 0x8741a94090a38493a983984063526052847187a380a35273507375a1a471a371a041 3 7 (-13016360563511) box27686_18_gram401 box27686_18_gram402
private theorem box27686_18_gram400_checked : box27686_18_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram398_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram400_run box27686_18_gram400_left_eq box27686_18_gram400_right_eq box27686_18_gram401_checked box27686_18_gram402_checked

def box27686_18_gram398 : Tree 12 := .split 46 0x8493984032108493217398402130321084938091645197415031a94098409140213063203210849321738073615260528471547153719831843150314031321087a375a352732173a073914375a1a471a37153714371703121303210 1 10 (126806222895172) box27686_18_gram399 box27686_18_gram400
private theorem box27686_18_gram398_checked : box27686_18_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram397_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram398_run box27686_18_gram398_left_eq box27686_18_gram398_right_eq box27686_18_gram399_checked box27686_18_gram400_checked

private def box27686_18_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram397_right.bind (run row27686Orientation.signs 32 0x61a58493a2732173a62198402130321061a58493a2732173a62121303210a2732173985361528471503191402130321064a5857384735273217380735371403121306320321087a375a321739543914387a175a1a4715471a37153714371703121303210))).map Grid.toRows)
private def box27686_18_gram403_run0 : Option (Grid 12) := box27686_18_gram403_run0Rows.map Grid.ofRows
private theorem box27686_18_gram403_run0_eq : (box27686_18_gram397_right.bind (run row27686Orientation.signs 32 0x61a58493a2732173a62198402130321061a58493a2732173a62121303210a2732173985361528471503191402130321064a5857384735273217380735371403121306320321087a375a321739543914387a175a1a4715471a37153714371703121303210)) = box27686_18_gram403_run0 := by decide +kernel

private def box27686_18_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram403_run0.bind (run row27686Orientation.signs 18 0x61a58493a2732173a62198402130321061a58493a2732173a62121303210a27321739853))).map Grid.toRows)
private def box27686_18_gram403_run32 : Option (Grid 12) := box27686_18_gram403_run32Rows.map Grid.ofRows
private theorem box27686_18_gram403_run32_eq : (box27686_18_gram403_run0.bind (run row27686Orientation.signs 18 0x61a58493a2732173a62198402130321061a58493a2732173a62121303210a27321739853)) = box27686_18_gram403_run32 := by decide +kernel

private theorem box27686_18_gram403_run : box27686_18_gram397_right.bind (run row27686Orientation.signs 50 0x61a58493a2732173a62198402130321061a58493a2732173a62121303210a2732173985361528471503191402130321064a5857384735273217380735371403121306320321087a375a321739543914387a175a1a4715471a37153714371703121303210) = box27686_18_gram403_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61a58493a2732173a62198402130321061a58493a2732173a62121303210a2732173985361528471503191402130321064a5857384735273217380735371403121306320321087a375a321739543914387a175a1a4715471a37153714371703121303210 box27686_18_gram403_run0_eq (box27686_18_gram403_run32_eq)

private def box27686_18_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram403_run32 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram403_left : Option (Grid 12) := box27686_18_gram403_leftRows.map Grid.ofRows
private theorem box27686_18_gram403_left_eq : splitChild? row27686Orientation.signs box27686_18_gram403_run32 0 0 1 10 (126806222895172) false = box27686_18_gram403_left := by decide +kernel

private def box27686_18_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram403_run32 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram403_right : Option (Grid 12) := box27686_18_gram403_rightRows.map Grid.ofRows
private theorem box27686_18_gram403_right_eq : splitChild? row27686Orientation.signs box27686_18_gram403_run32 0 0 1 10 (126806222895172) true = box27686_18_gram403_right := by decide +kernel

private def box27686_18_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram403_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a693a9836352967163719741a62186217621a94098409140321061a597a382a390a38493a983a27382735273817380737653635284715371a041a621a940984061a587a375a380a35273a07387a175a1a471a371a621))).map Grid.toRows)
private def box27686_18_gram404_run0 : Option (Grid 12) := box27686_18_gram404_run0Rows.map Grid.ofRows
private theorem box27686_18_gram404_run0_eq : (box27686_18_gram403_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a693a9836352967163719741a62186217621a94098409140321061a597a382a390a38493a983a27382735273817380737653635284715371a041a621a940984061a587a375a380a35273a07387a175a1a471a371a621)) = box27686_18_gram404_run0 := by decide +kernel

private def box27686_18_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram404_run0.bind (run row27686Orientation.signs 16 0x63a996b863b8b39898b6a693a9836352967163719741a62186217621a9409840))).map Grid.toRows)
private def box27686_18_gram404_run32 : Option (Grid 12) := box27686_18_gram404_run32Rows.map Grid.ofRows
private theorem box27686_18_gram404_run32_eq : (box27686_18_gram404_run0.bind (run row27686Orientation.signs 16 0x63a996b863b8b39898b6a693a9836352967163719741a62186217621a9409840)) = box27686_18_gram404_run32 := by decide +kernel

private theorem box27686_18_gram404_run : box27686_18_gram403_left.bind (run row27686Orientation.signs 48 0x63a996b863b8b39898b6a693a9836352967163719741a62186217621a94098409140321061a597a382a390a38493a983a27382735273817380737653635284715371a041a621a940984061a587a375a380a35273a07387a175a1a471a371a621) = box27686_18_gram404_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63a996b863b8b39898b6a693a9836352967163719741a62186217621a94098409140321061a597a382a390a38493a983a27382735273817380737653635284715371a041a621a940984061a587a375a380a35273a07387a175a1a471a371a621 box27686_18_gram404_run0_eq (box27686_18_gram404_run32_eq)

def box27686_18_gram404 : Tree 12 := .close 48 0x63a996b863b8b39898b6a693a9836352967163719741a62186217621a94098409140321061a597a382a390a38493a983a27382735273817380737653635284715371a041a621a940984061a587a375a380a35273a07387a175a1a471a371a621
private theorem box27686_18_gram404_checked : box27686_18_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram403_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram404_run (by decide +kernel)

private def box27686_18_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram403_right.bind (run row27686Orientation.signs 32 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a6938493a9839840961086b998b661a5849376326371a6218621a9409840961086b961a58493a2738273607263526052a05150414231a6217621984021309610321061a58493a27352732173807376a2605284715471a62198402130321061a587a380a38493a273527321738073507387a175a1a471a371a041a621984021303210))).map Grid.toRows)
private def box27686_18_gram405_run0 : Option (Grid 12) := box27686_18_gram405_run0Rows.map Grid.ofRows
private theorem box27686_18_gram405_run0_eq : (box27686_18_gram403_right.bind (run row27686Orientation.signs 32 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a6938493a9839840961086b998b661a5849376326371a6218621a9409840961086b961a58493a2738273607263526052a05150414231a6217621984021309610321061a58493a27352732173807376a2605284715471a62198402130321061a587a380a38493a273527321738073507387a175a1a471a371a041a621984021303210)) = box27686_18_gram405_run0 := by decide +kernel

private def box27686_18_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram405_run0.bind (run row27686Orientation.signs 32 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a6938493a9839840961086b998b661a5849376326371a6218621a9409840961086b961a58493a2738273607263526052a05150414231a62176219840213096103210))).map Grid.toRows)
private def box27686_18_gram405_run32 : Option (Grid 12) := box27686_18_gram405_run32Rows.map Grid.ofRows
private theorem box27686_18_gram405_run32_eq : (box27686_18_gram405_run0.bind (run row27686Orientation.signs 32 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a6938493a9839840961086b998b661a5849376326371a6218621a9409840961086b961a58493a2738273607263526052a05150414231a62176219840213096103210)) = box27686_18_gram405_run32 := by decide +kernel

private def box27686_18_gram405_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram405_run32.bind (run row27686Orientation.signs 32 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a693))).map Grid.toRows)
private def box27686_18_gram405_run64 : Option (Grid 12) := box27686_18_gram405_run64Rows.map Grid.ofRows
private theorem box27686_18_gram405_run64_eq : (box27686_18_gram405_run32.bind (run row27686Orientation.signs 32 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a693)) = box27686_18_gram405_run64 := by decide +kernel

private def box27686_18_gram405_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram405_run64.bind (run row27686Orientation.signs 4 0x6394635464939683))).map Grid.toRows)
private def box27686_18_gram405_run96 : Option (Grid 12) := box27686_18_gram405_run96Rows.map Grid.ofRows
private theorem box27686_18_gram405_run96_eq : (box27686_18_gram405_run64.bind (run row27686Orientation.signs 4 0x6394635464939683)) = box27686_18_gram405_run96 := by decide +kernel

private theorem box27686_18_gram405_run : box27686_18_gram403_right.bind (run row27686Orientation.signs 100 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a6938493a9839840961086b998b661a5849376326371a6218621a9409840961086b961a58493a2738273607263526052a05150414231a6217621984021309610321061a58493a27352732173807376a2605284715471a62198402130321061a587a380a38493a273527321738073507387a175a1a471a371a041a621984021303210) = box27686_18_gram405_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a6938493a9839840961086b998b661a5849376326371a6218621a9409840961086b961a58493a2738273607263526052a05150414231a6217621984021309610321061a58493a27352732173807376a2605284715471a62198402130321061a587a380a38493a273527321738073507387a175a1a471a371a041a621984021303210 box27686_18_gram405_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a6938493a9839840961086b998b661a5849376326371a6218621a9409840961086b961a58493a2738273607263526052a05150414231a62176219840213096103210 box27686_18_gram405_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a693 box27686_18_gram405_run64_eq (box27686_18_gram405_run96_eq)))

def box27686_18_gram405 : Tree 12 := .close 100 0x6394635464939683649264719861632186b963b996b8b39898b661a592a3a693a98386219840961086b998b661a5a6938493a98364a18091826186219840961086b998b661a5a6938493a9839840961086b998b661a5849376326371a6218621a9409840961086b961a58493a2738273607263526052a05150414231a6217621984021309610321061a58493a27352732173807376a2605284715471a62198402130321061a587a380a38493a273527321738073507387a175a1a471a371a041a621984021303210
private theorem box27686_18_gram405_checked : box27686_18_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram403_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram405_run (by decide +kernel)

def box27686_18_gram403 : Tree 12 := .split 50 0x61a58493a2732173a62198402130321061a58493a2732173a62121303210a2732173985361528471503191402130321064a5857384735273217380735371403121306320321087a375a321739543914387a175a1a4715471a37153714371703121303210 1 10 (126806222895172) box27686_18_gram404 box27686_18_gram405
private theorem box27686_18_gram403_checked : box27686_18_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram397_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram403_run box27686_18_gram403_left_eq box27686_18_gram403_right_eq box27686_18_gram404_checked box27686_18_gram405_checked

def box27686_18_gram397 : Tree 12 := .split 4 0x2173321021732130 1 7 (-80811193547058) box27686_18_gram398 box27686_18_gram403
private theorem box27686_18_gram397_checked : box27686_18_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram387_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram397_run box27686_18_gram397_left_eq box27686_18_gram397_right_eq box27686_18_gram398_checked box27686_18_gram403_checked

def box27686_18_gram387 : Tree 12 := .split 2 0x87a175a1 3 7 (-18970789882913) box27686_18_gram388 box27686_18_gram397
theorem box27686_18_gram387_checked : box27686_18_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram386_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram387_run box27686_18_gram387_left_eq box27686_18_gram387_right_eq box27686_18_gram388_checked box27686_18_gram397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
