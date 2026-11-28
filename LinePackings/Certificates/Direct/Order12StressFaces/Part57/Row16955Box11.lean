module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box16955_11_start : Option (Grid 12) := box16955_11_startRows.map Grid.ofRows
private theorem box16955_11_start_eq : (some (angleStart row16955Pattern row16955Cuts (208221114021707, 208590549928640))) = box16955_11_start := by decide +kernel

private def box16955_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_start.bind (run row16955Orientation.signs 5 0x40212140a8b6b2a66542))).map Grid.toRows)
private def box16955_11_gram0_run0 : Option (Grid 12) := box16955_11_gram0_run0Rows.map Grid.ofRows
private theorem box16955_11_gram0_run0_eq : (box16955_11_start.bind (run row16955Orientation.signs 5 0x40212140a8b6b2a66542)) = box16955_11_gram0_run0 := by decide +kernel

private theorem box16955_11_gram0_run : box16955_11_start.bind (run row16955Orientation.signs 5 0x40212140a8b6b2a66542) = box16955_11_gram0_run0 :=
  box16955_11_gram0_run0_eq

private def box16955_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram0_run0 0 0 0 4 (70041860138305) false).map Grid.toRows)
private def box16955_11_gram0_left : Option (Grid 12) := box16955_11_gram0_leftRows.map Grid.ofRows
private theorem box16955_11_gram0_left_eq : splitChild? row16955Orientation.signs box16955_11_gram0_run0 0 0 0 4 (70041860138305) false = box16955_11_gram0_left := by decide +kernel

private def box16955_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram0_run0 0 0 0 4 (70041860138305) true).map Grid.toRows)
private def box16955_11_gram0_right : Option (Grid 12) := box16955_11_gram0_rightRows.map Grid.ofRows
private theorem box16955_11_gram0_right_eq : splitChild? row16955Orientation.signs box16955_11_gram0_run0 0 0 0 4 (70041860138305) true = box16955_11_gram0_right := by decide +kernel

private def box16955_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram0_left.bind (run row16955Orientation.signs 1 0x7064))).map Grid.toRows)
private def box16955_11_gram1_run0 : Option (Grid 12) := box16955_11_gram1_run0Rows.map Grid.ofRows
private theorem box16955_11_gram1_run0_eq : (box16955_11_gram0_left.bind (run row16955Orientation.signs 1 0x7064)) = box16955_11_gram1_run0 := by decide +kernel

private theorem box16955_11_gram1_run : box16955_11_gram0_left.bind (run row16955Orientation.signs 1 0x7064) = box16955_11_gram1_run0 :=
  box16955_11_gram1_run0_eq

private def box16955_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram1_run0 0 0 0 4 (48315010811381) false).map Grid.toRows)
private def box16955_11_gram1_left : Option (Grid 12) := box16955_11_gram1_leftRows.map Grid.ofRows
private theorem box16955_11_gram1_left_eq : splitChild? row16955Orientation.signs box16955_11_gram1_run0 0 0 0 4 (48315010811381) false = box16955_11_gram1_left := by decide +kernel

private def box16955_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram1_run0 0 0 0 4 (48315010811381) true).map Grid.toRows)
private def box16955_11_gram1_right : Option (Grid 12) := box16955_11_gram1_rightRows.map Grid.ofRows
private theorem box16955_11_gram1_right_eq : splitChild? row16955Orientation.signs box16955_11_gram1_run0 0 0 0 4 (48315010811381) true = box16955_11_gram1_right := by decide +kernel

private def box16955_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram1_left.bind (run row16955Orientation.signs 8 0x65909460b0965096b3866072a1427042))).map Grid.toRows)
private def box16955_11_gram2_run0 : Option (Grid 12) := box16955_11_gram2_run0Rows.map Grid.ofRows
private theorem box16955_11_gram2_run0_eq : (box16955_11_gram1_left.bind (run row16955Orientation.signs 8 0x65909460b0965096b3866072a1427042)) = box16955_11_gram2_run0 := by decide +kernel

private theorem box16955_11_gram2_run : box16955_11_gram1_left.bind (run row16955Orientation.signs 8 0x65909460b0965096b3866072a1427042) = box16955_11_gram2_run0 :=
  box16955_11_gram2_run0_eq

private def box16955_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram2_run0 0 0 0 4 (37451586147919) false).map Grid.toRows)
private def box16955_11_gram2_left : Option (Grid 12) := box16955_11_gram2_leftRows.map Grid.ofRows
private theorem box16955_11_gram2_left_eq : splitChild? row16955Orientation.signs box16955_11_gram2_run0 0 0 0 4 (37451586147919) false = box16955_11_gram2_left := by decide +kernel

private def box16955_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram2_run0 0 0 0 4 (37451586147919) true).map Grid.toRows)
private def box16955_11_gram2_right : Option (Grid 12) := box16955_11_gram2_rightRows.map Grid.ofRows
private theorem box16955_11_gram2_right_eq : splitChild? row16955Orientation.signs box16955_11_gram2_run0 0 0 0 4 (37451586147919) true = box16955_11_gram2_right := by decide +kernel

private def box16955_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram2_left.bind (run row16955Orientation.signs 32 0x70b880b6b086b795b0959054b562756265425042b781b690b24054ba50b95497b086b795b56275626542b042b690b4909760b460b24054ba80b6b186b086b295b1a4b594b042b690b490b295b042b490b5609460b29590435042b560946092605497a186b086b08390436590976094606140b0a65096b386a0869043807260727142704250428271a04194606340924021404310))).map Grid.toRows)
private def box16955_11_gram3_run0 : Option (Grid 12) := box16955_11_gram3_run0Rows.map Grid.ofRows
private theorem box16955_11_gram3_run0_eq : (box16955_11_gram2_left.bind (run row16955Orientation.signs 32 0x70b880b6b086b795b0959054b562756265425042b781b690b24054ba50b95497b086b795b56275626542b042b690b4909760b460b24054ba80b6b186b086b295b1a4b594b042b690b490b295b042b490b5609460b29590435042b560946092605497a186b086b08390436590976094606140b0a65096b386a0869043807260727142704250428271a04194606340924021404310)) = box16955_11_gram3_run0 := by decide +kernel

private def box16955_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram3_run0.bind (run row16955Orientation.signs 32 0x70b880b6b086b795b0959054b562756265425042b781b690b24054ba50b95497b086b795b56275626542b042b690b4909760b460b24054ba80b6b186b086b295b1a4b594b042b690b490b295b042b490b5609460))).map Grid.toRows)
private def box16955_11_gram3_run32 : Option (Grid 12) := box16955_11_gram3_run32Rows.map Grid.ofRows
private theorem box16955_11_gram3_run32_eq : (box16955_11_gram3_run0.bind (run row16955Orientation.signs 32 0x70b880b6b086b795b0959054b562756265425042b781b690b24054ba50b95497b086b795b56275626542b042b690b4909760b460b24054ba80b6b186b086b295b1a4b594b042b690b490b295b042b490b5609460)) = box16955_11_gram3_run32 := by decide +kernel

private def box16955_11_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram3_run32.bind (run row16955Orientation.signs 10 0x70b880b6b086b795b0959054b562756265425042))).map Grid.toRows)
private def box16955_11_gram3_run64 : Option (Grid 12) := box16955_11_gram3_run64Rows.map Grid.ofRows
private theorem box16955_11_gram3_run64_eq : (box16955_11_gram3_run32.bind (run row16955Orientation.signs 10 0x70b880b6b086b795b0959054b562756265425042)) = box16955_11_gram3_run64 := by decide +kernel

private theorem box16955_11_gram3_run : box16955_11_gram2_left.bind (run row16955Orientation.signs 74 0x70b880b6b086b795b0959054b562756265425042b781b690b24054ba50b95497b086b795b56275626542b042b690b4909760b460b24054ba80b6b186b086b295b1a4b594b042b690b490b295b042b490b5609460b29590435042b560946092605497a186b086b08390436590976094606140b0a65096b386a0869043807260727142704250428271a04194606340924021404310) = box16955_11_gram3_run64 :=
  run_from_eq row16955Orientation.signs 32 42 0x70b880b6b086b795b0959054b562756265425042b781b690b24054ba50b95497b086b795b56275626542b042b690b4909760b460b24054ba80b6b186b086b295b1a4b594b042b690b490b295b042b490b5609460b29590435042b560946092605497a186b086b08390436590976094606140b0a65096b386a0869043807260727142704250428271a04194606340924021404310 box16955_11_gram3_run0_eq (run_from_eq row16955Orientation.signs 32 10 0x70b880b6b086b795b0959054b562756265425042b781b690b24054ba50b95497b086b795b56275626542b042b690b4909760b460b24054ba80b6b186b086b295b1a4b594b042b690b490b295b042b490b5609460 box16955_11_gram3_run32_eq (box16955_11_gram3_run64_eq))

def box16955_11_gram3 : Tree 12 := .close 74 0x70b880b6b086b795b0959054b562756265425042b781b690b24054ba50b95497b086b795b56275626542b042b690b4909760b460b24054ba80b6b186b086b295b1a4b594b042b690b490b295b042b490b5609460b29590435042b560946092605497a186b086b08390436590976094606140b0a65096b386a0869043807260727142704250428271a04194606340924021404310
private theorem box16955_11_gram3_checked : box16955_11_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_11_gram3_run (by decide +kernel)

private def box16955_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram2_right.bind (run row16955Orientation.signs 32 0x824384b2b482847284328271b49082b6b2957164b583b283b0839043b342853285718271b4908570856094609260614085bab295b0657164b0838073b5638543924390436172807260726542734263427142614270425042843254325132827163409240324021404310))).map Grid.toRows)
private def box16955_11_gram4_run0 : Option (Grid 12) := box16955_11_gram4_run0Rows.map Grid.ofRows
private theorem box16955_11_gram4_run0_eq : (box16955_11_gram2_right.bind (run row16955Orientation.signs 32 0x824384b2b482847284328271b49082b6b2957164b583b283b0839043b342853285718271b4908570856094609260614085bab295b0657164b0838073b5638543924390436172807260726542734263427142614270425042843254325132827163409240324021404310)) = box16955_11_gram4_run0 := by decide +kernel

private def box16955_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram4_run0.bind (run row16955Orientation.signs 21 0x824384b2b482847284328271b49082b6b2957164b583b283b0839043b342853285718271b49085708560))).map Grid.toRows)
private def box16955_11_gram4_run32 : Option (Grid 12) := box16955_11_gram4_run32Rows.map Grid.ofRows
private theorem box16955_11_gram4_run32_eq : (box16955_11_gram4_run0.bind (run row16955Orientation.signs 21 0x824384b2b482847284328271b49082b6b2957164b583b283b0839043b342853285718271b49085708560)) = box16955_11_gram4_run32 := by decide +kernel

private theorem box16955_11_gram4_run : box16955_11_gram2_right.bind (run row16955Orientation.signs 53 0x824384b2b482847284328271b49082b6b2957164b583b283b0839043b342853285718271b4908570856094609260614085bab295b0657164b0838073b5638543924390436172807260726542734263427142614270425042843254325132827163409240324021404310) = box16955_11_gram4_run32 :=
  run_from_eq row16955Orientation.signs 32 21 0x824384b2b482847284328271b49082b6b2957164b583b283b0839043b342853285718271b4908570856094609260614085bab295b0657164b0838073b5638543924390436172807260726542734263427142614270425042843254325132827163409240324021404310 box16955_11_gram4_run0_eq (box16955_11_gram4_run32_eq)

def box16955_11_gram4 : Tree 12 := .close 53 0x824384b2b482847284328271b49082b6b2957164b583b283b0839043b342853285718271b4908570856094609260614085bab295b0657164b0838073b5638543924390436172807260726542734263427142614270425042843254325132827163409240324021404310
private theorem box16955_11_gram4_checked : box16955_11_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_11_gram4_run (by decide +kernel)

def box16955_11_gram2 : Tree 12 := .split 8 0x65909460b0965096b3866072a1427042 0 4 (37451586147919) box16955_11_gram3 box16955_11_gram4
private theorem box16955_11_gram2_checked : box16955_11_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_11_gram2_run box16955_11_gram2_left_eq box16955_11_gram2_right_eq box16955_11_gram3_checked box16955_11_gram4_checked

private def box16955_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram1_right.bind (run row16955Orientation.signs 25 0x9043504394605497904397609460b2957164b493b56392439043614294609260b39761726072734263427042324021404310))).map Grid.toRows)
private def box16955_11_gram5_run0 : Option (Grid 12) := box16955_11_gram5_run0Rows.map Grid.ofRows
private theorem box16955_11_gram5_run0_eq : (box16955_11_gram1_right.bind (run row16955Orientation.signs 25 0x9043504394605497904397609460b2957164b493b56392439043614294609260b39761726072734263427042324021404310)) = box16955_11_gram5_run0 := by decide +kernel

private theorem box16955_11_gram5_run : box16955_11_gram1_right.bind (run row16955Orientation.signs 25 0x9043504394605497904397609460b2957164b493b56392439043614294609260b39761726072734263427042324021404310) = box16955_11_gram5_run0 :=
  box16955_11_gram5_run0_eq

private def box16955_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram5_run0 0 0 0 4 (59178435474843) false).map Grid.toRows)
private def box16955_11_gram5_left : Option (Grid 12) := box16955_11_gram5_leftRows.map Grid.ofRows
private theorem box16955_11_gram5_left_eq : splitChild? row16955Orientation.signs box16955_11_gram5_run0 0 0 0 4 (59178435474843) false = box16955_11_gram5_left := by decide +kernel

private def box16955_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram5_run0 0 0 0 4 (59178435474843) true).map Grid.toRows)
private def box16955_11_gram5_right : Option (Grid 12) := box16955_11_gram5_rightRows.map Grid.ofRows
private theorem box16955_11_gram5_right_eq : splitChild? row16955Orientation.signs box16955_11_gram5_run0 0 0 0 4 (59178435474843) true = box16955_11_gram5_right := by decide +kernel

private def box16955_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram5_left.bind (run row16955Orientation.signs 29 0x84b2b482847284328271b48782b6b795b2957164b493b283b563924375626542b342634261428432543281328271659094609260324021404310))).map Grid.toRows)
private def box16955_11_gram6_run0 : Option (Grid 12) := box16955_11_gram6_run0Rows.map Grid.ofRows
private theorem box16955_11_gram6_run0_eq : (box16955_11_gram5_left.bind (run row16955Orientation.signs 29 0x84b2b482847284328271b48782b6b795b2957164b493b283b563924375626542b342634261428432543281328271659094609260324021404310)) = box16955_11_gram6_run0 := by decide +kernel

private theorem box16955_11_gram6_run : box16955_11_gram5_left.bind (run row16955Orientation.signs 29 0x84b2b482847284328271b48782b6b795b2957164b493b283b563924375626542b342634261428432543281328271659094609260324021404310) = box16955_11_gram6_run0 :=
  box16955_11_gram6_run0_eq

def box16955_11_gram6 : Tree 12 := .close 29 0x84b2b482847284328271b48782b6b795b2957164b493b283b563924375626542b342634261428432543281328271659094609260324021404310
private theorem box16955_11_gram6_checked : box16955_11_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box16955_11_gram6_run (by decide +kernel)

private def box16955_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram5_right.bind (run row16955Orientation.signs 21 0x32b8b39782b6b795b295b283b563924375626542b3427342634254328271659097609460324021404310))).map Grid.toRows)
private def box16955_11_gram7_run0 : Option (Grid 12) := box16955_11_gram7_run0Rows.map Grid.ofRows
private theorem box16955_11_gram7_run0_eq : (box16955_11_gram5_right.bind (run row16955Orientation.signs 21 0x32b8b39782b6b795b295b283b563924375626542b3427342634254328271659097609460324021404310)) = box16955_11_gram7_run0 := by decide +kernel

private theorem box16955_11_gram7_run : box16955_11_gram5_right.bind (run row16955Orientation.signs 21 0x32b8b39782b6b795b295b283b563924375626542b3427342634254328271659097609460324021404310) = box16955_11_gram7_run0 :=
  box16955_11_gram7_run0_eq

def box16955_11_gram7 : Tree 12 := .close 21 0x32b8b39782b6b795b295b283b563924375626542b3427342634254328271659097609460324021404310
private theorem box16955_11_gram7_checked : box16955_11_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box16955_11_gram7_run (by decide +kernel)

def box16955_11_gram5 : Tree 12 := .split 25 0x9043504394605497904397609460b2957164b493b56392439043614294609260b39761726072734263427042324021404310 0 4 (59178435474843) box16955_11_gram6 box16955_11_gram7
private theorem box16955_11_gram5_checked : box16955_11_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box16955_11_gram5_run box16955_11_gram5_left_eq box16955_11_gram5_right_eq box16955_11_gram6_checked box16955_11_gram7_checked

def box16955_11_gram1 : Tree 12 := .split 1 0x7064 0 4 (48315010811381) box16955_11_gram2 box16955_11_gram5
private theorem box16955_11_gram1_checked : box16955_11_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_11_gram1_run box16955_11_gram1_left_eq box16955_11_gram1_right_eq box16955_11_gram2_checked box16955_11_gram5_checked

private def box16955_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram0_right.bind (run row16955Orientation.signs 32 0x9760b29592647164b493b5636072614270429460634021406042923140216590324021404310b36570649254b563914361726042504240219460634021404310))).map Grid.toRows)
private def box16955_11_gram8_run0 : Option (Grid 12) := box16955_11_gram8_run0Rows.map Grid.ofRows
private theorem box16955_11_gram8_run0_eq : (box16955_11_gram0_right.bind (run row16955Orientation.signs 32 0x9760b29592647164b493b5636072614270429460634021406042923140216590324021404310b36570649254b563914361726042504240219460634021404310)) = box16955_11_gram8_run0 := by decide +kernel

private theorem box16955_11_gram8_run : box16955_11_gram0_right.bind (run row16955Orientation.signs 32 0x9760b29592647164b493b5636072614270429460634021406042923140216590324021404310b36570649254b563914361726042504240219460634021404310) = box16955_11_gram8_run0 :=
  box16955_11_gram8_run0_eq

private def box16955_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram8_run0 0 0 0 4 (85518227813280) false).map Grid.toRows)
private def box16955_11_gram8_left : Option (Grid 12) := box16955_11_gram8_leftRows.map Grid.ofRows
private theorem box16955_11_gram8_left_eq : splitChild? row16955Orientation.signs box16955_11_gram8_run0 0 0 0 4 (85518227813280) false = box16955_11_gram8_left := by decide +kernel

private def box16955_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_11_gram8_run0 0 0 0 4 (85518227813280) true).map Grid.toRows)
private def box16955_11_gram8_right : Option (Grid 12) := box16955_11_gram8_rightRows.map Grid.ofRows
private theorem box16955_11_gram8_right_eq : splitChild? row16955Orientation.signs box16955_11_gram8_run0 0 0 0 4 (85518227813280) true = box16955_11_gram8_right := by decide +kernel

private def box16955_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram8_left.bind (run row16955Orientation.signs 19 0x32b8b39782b6b386b795b295b283b5637562b342734263428271923163403240914021404310))).map Grid.toRows)
private def box16955_11_gram9_run0 : Option (Grid 12) := box16955_11_gram9_run0Rows.map Grid.ofRows
private theorem box16955_11_gram9_run0_eq : (box16955_11_gram8_left.bind (run row16955Orientation.signs 19 0x32b8b39782b6b386b795b295b283b5637562b342734263428271923163403240914021404310)) = box16955_11_gram9_run0 := by decide +kernel

private theorem box16955_11_gram9_run : box16955_11_gram8_left.bind (run row16955Orientation.signs 19 0x32b8b39782b6b386b795b295b283b5637562b342734263428271923163403240914021404310) = box16955_11_gram9_run0 :=
  box16955_11_gram9_run0_eq

def box16955_11_gram9 : Tree 12 := .close 19 0x32b8b39782b6b386b795b295b283b5637562b342734263428271923163403240914021404310
private theorem box16955_11_gram9_checked : box16955_11_gram9.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box16955_11_gram9_run (by decide +kernel)

private def box16955_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_11_gram8_right.bind (run row16955Orientation.signs 13 0x32b8b396b386b295b56382719231634032409140214043103210))).map Grid.toRows)
private def box16955_11_gram10_run0 : Option (Grid 12) := box16955_11_gram10_run0Rows.map Grid.ofRows
private theorem box16955_11_gram10_run0_eq : (box16955_11_gram8_right.bind (run row16955Orientation.signs 13 0x32b8b396b386b295b56382719231634032409140214043103210)) = box16955_11_gram10_run0 := by decide +kernel

private theorem box16955_11_gram10_run : box16955_11_gram8_right.bind (run row16955Orientation.signs 13 0x32b8b396b386b295b56382719231634032409140214043103210) = box16955_11_gram10_run0 :=
  box16955_11_gram10_run0_eq

def box16955_11_gram10 : Tree 12 := .close 13 0x32b8b396b386b295b56382719231634032409140214043103210
private theorem box16955_11_gram10_checked : box16955_11_gram10.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box16955_11_gram10_run (by decide +kernel)

def box16955_11_gram8 : Tree 12 := .split 32 0x9760b29592647164b493b5636072614270429460634021406042923140216590324021404310b36570649254b563914361726042504240219460634021404310 0 4 (85518227813280) box16955_11_gram9 box16955_11_gram10
private theorem box16955_11_gram8_checked : box16955_11_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_11_gram8_run box16955_11_gram8_left_eq box16955_11_gram8_right_eq box16955_11_gram9_checked box16955_11_gram10_checked

def box16955_11_gram0 : Tree 12 := .split 5 0x40212140a8b6b2a66542 0 4 (70041860138305) box16955_11_gram1 box16955_11_gram8
private theorem box16955_11_gram0_checked : box16955_11_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_11_start = true :=
  Tree.checkToFrom_split_eq box16955_11_gram0_run box16955_11_gram0_left_eq box16955_11_gram0_right_eq box16955_11_gram1_checked box16955_11_gram8_checked

def box16955_11 : CoherenceTree 12 := .box box16955_11_gram0

theorem box16955_11_checked : box16955_11.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box16955_11_gram0)
    box16955_11_start_eq box16955_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
