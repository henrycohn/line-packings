module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram407_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_3_gram408_run0 : Option (Grid 12) := box27686_3_gram408_run0Rows.map Grid.ofRows
private theorem box27686_3_gram408_run0_eq : (box27686_3_gram407_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_3_gram408_run0 := by decide +kernel

private theorem box27686_3_gram408_run : box27686_3_gram407_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_3_gram408_run0 :=
  box27686_3_gram408_run0_eq

private def box27686_3_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram408_run0 0 0 3 7 (34890056494875) false).map Grid.toRows)
private def box27686_3_gram408_left : Option (Grid 12) := box27686_3_gram408_leftRows.map Grid.ofRows
private theorem box27686_3_gram408_left_eq : splitChild? row27686Orientation.signs box27686_3_gram408_run0 0 0 3 7 (34890056494875) false = box27686_3_gram408_left := by decide +kernel

private def box27686_3_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram408_run0 0 0 3 7 (34890056494875) true).map Grid.toRows)
private def box27686_3_gram408_right : Option (Grid 12) := box27686_3_gram408_rightRows.map Grid.ofRows
private theorem box27686_3_gram408_right_eq : splitChild? row27686Orientation.signs box27686_3_gram408_run0 0 0 3 7 (34890056494875) true = box27686_3_gram408_right := by decide +kernel

private def box27686_3_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram408_left.bind (run row27686Orientation.signs 32 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a1918021309810321063b8b39871949174978381732173807386727132703287a1809191802130981032107194917497838273817321738073765363727132703287a175a17031918021309810321091749783217380737132703287a1983021303210817321738073703287a1213032108173217387a1213032108173217370313270))).map Grid.toRows)
private def box27686_3_gram409_run0 : Option (Grid 12) := box27686_3_gram409_run0Rows.map Grid.ofRows
private theorem box27686_3_gram409_run0_eq : (box27686_3_gram408_left.bind (run row27686Orientation.signs 32 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a1918021309810321063b8b39871949174978381732173807386727132703287a1809191802130981032107194917497838273817321738073765363727132703287a175a17031918021309810321091749783217380737132703287a1983021303210817321738073703287a1213032108173217387a1213032108173217370313270)) = box27686_3_gram409_run0 := by decide +kernel

private def box27686_3_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram409_run0.bind (run row27686Orientation.signs 32 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a1918021309810321063b8b39871949174978381732173807386727132703287a1809191802130981032107194917497838273817321738073765363727132703287a1))).map Grid.toRows)
private def box27686_3_gram409_run32 : Option (Grid 12) := box27686_3_gram409_run32Rows.map Grid.ofRows
private theorem box27686_3_gram409_run32_eq : (box27686_3_gram409_run0.bind (run row27686Orientation.signs 32 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a1918021309810321063b8b39871949174978381732173807386727132703287a1809191802130981032107194917497838273817321738073765363727132703287a1)) = box27686_3_gram409_run32 := by decide +kernel

private def box27686_3_gram409_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram409_run32.bind (run row27686Orientation.signs 23 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a19180))).map Grid.toRows)
private def box27686_3_gram409_run64 : Option (Grid 12) := box27686_3_gram409_run64Rows.map Grid.ofRows
private theorem box27686_3_gram409_run64_eq : (box27686_3_gram409_run32.bind (run row27686Orientation.signs 23 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a19180)) = box27686_3_gram409_run64 := by decide +kernel

private theorem box27686_3_gram409_run : box27686_3_gram408_left.bind (run row27686Orientation.signs 87 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a1918021309810321063b8b39871949174978381732173807386727132703287a1809191802130981032107194917497838273817321738073765363727132703287a175a17031918021309810321091749783217380737132703287a1983021303210817321738073703287a1213032108173217387a1213032108173217370313270) = box27686_3_gram409_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a1918021309810321063b8b39871949174978381732173807386727132703287a1809191802130981032107194917497838273817321738073765363727132703287a175a17031918021309810321091749783217380737132703287a1983021303210817321738073703287a1213032108173217387a1213032108173217370313270 box27686_3_gram409_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a1918021309810321063b8b39871949174978381732173807386727132703287a1809191802130981032107194917497838273817321738073765363727132703287a1 box27686_3_gram409_run32_eq (box27686_3_gram409_run64_eq))

def box27686_3_gram409 : Tree 12 := .close 87 0x82b6b27686738273b7636372763287a1321063b996b8b398b7947194978386738173217363727632713287a1918021309810321063b8b39871949174978381732173807386727132703287a1809191802130981032107194917497838273817321738073765363727132703287a175a17031918021309810321091749783217380737132703287a1983021303210817321738073703287a1213032108173217387a1213032108173217370313270
private theorem box27686_3_gram409_checked : box27686_3_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram408_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram409_run (by decide +kernel)

private def box27686_3_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram408_right.bind (run row27686Orientation.signs 8 0x817321738073703287a1213081733270))).map Grid.toRows)
private def box27686_3_gram410_run0 : Option (Grid 12) := box27686_3_gram410_run0Rows.map Grid.ofRows
private theorem box27686_3_gram410_run0_eq : (box27686_3_gram408_right.bind (run row27686Orientation.signs 8 0x817321738073703287a1213081733270)) = box27686_3_gram410_run0 := by decide +kernel

private theorem box27686_3_gram410_run : box27686_3_gram408_right.bind (run row27686Orientation.signs 8 0x817321738073703287a1213081733270) = box27686_3_gram410_run0 :=
  box27686_3_gram410_run0_eq

private def box27686_3_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram410_run0 0 0 1 7 (-38880622799190) false).map Grid.toRows)
private def box27686_3_gram410_left : Option (Grid 12) := box27686_3_gram410_leftRows.map Grid.ofRows
private theorem box27686_3_gram410_left_eq : splitChild? row27686Orientation.signs box27686_3_gram410_run0 0 0 1 7 (-38880622799190) false = box27686_3_gram410_left := by decide +kernel

private def box27686_3_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram410_run0 0 0 1 7 (-38880622799190) true).map Grid.toRows)
private def box27686_3_gram410_right : Option (Grid 12) := box27686_3_gram410_rightRows.map Grid.ofRows
private theorem box27686_3_gram410_right_eq : splitChild? row27686Orientation.signs box27686_3_gram410_run0 0 0 1 7 (-38880622799190) true = box27686_3_gram410_right := by decide +kernel

private def box27686_3_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram410_left.bind (run row27686Orientation.signs 30 0x87418490819098104098809471849084987491749783807387a1408184719741874184909180981084a7917497838173807387a1a471847170319830))).map Grid.toRows)
private def box27686_3_gram411_run0 : Option (Grid 12) := box27686_3_gram411_run0Rows.map Grid.ofRows
private theorem box27686_3_gram411_run0_eq : (box27686_3_gram410_left.bind (run row27686Orientation.signs 30 0x87418490819098104098809471849084987491749783807387a1408184719741874184909180981084a7917497838173807387a1a471847170319830)) = box27686_3_gram411_run0 := by decide +kernel

private theorem box27686_3_gram411_run : box27686_3_gram410_left.bind (run row27686Orientation.signs 30 0x87418490819098104098809471849084987491749783807387a1408184719741874184909180981084a7917497838173807387a1a471847170319830) = box27686_3_gram411_run0 :=
  box27686_3_gram411_run0_eq

def box27686_3_gram411 : Tree 12 := .close 30 0x87418490819098104098809471849084987491749783807387a1408184719741874184909180981084a7917497838173807387a1a471847170319830
private theorem box27686_3_gram411_checked : box27686_3_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram411_run (by decide +kernel)

private def box27686_3_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram410_right.bind (run row27686Orientation.signs 32 0x637232107653637221303210765363727032213032102130321076536372213032109830213032102173765363723210817321737653637287a175a1847121303210))).map Grid.toRows)
private def box27686_3_gram412_run0 : Option (Grid 12) := box27686_3_gram412_run0Rows.map Grid.ofRows
private theorem box27686_3_gram412_run0_eq : (box27686_3_gram410_right.bind (run row27686Orientation.signs 32 0x637232107653637221303210765363727032213032102130321076536372213032109830213032102173765363723210817321737653637287a175a1847121303210)) = box27686_3_gram412_run0 := by decide +kernel

private def box27686_3_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram412_run0.bind (run row27686Orientation.signs 1 0x6372))).map Grid.toRows)
private def box27686_3_gram412_run32 : Option (Grid 12) := box27686_3_gram412_run32Rows.map Grid.ofRows
private theorem box27686_3_gram412_run32_eq : (box27686_3_gram412_run0.bind (run row27686Orientation.signs 1 0x6372)) = box27686_3_gram412_run32 := by decide +kernel

private theorem box27686_3_gram412_run : box27686_3_gram410_right.bind (run row27686Orientation.signs 33 0x637232107653637221303210765363727032213032102130321076536372213032109830213032102173765363723210817321737653637287a175a1847121303210) = box27686_3_gram412_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x637232107653637221303210765363727032213032102130321076536372213032109830213032102173765363723210817321737653637287a175a1847121303210 box27686_3_gram412_run0_eq (box27686_3_gram412_run32_eq)

private def box27686_3_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram412_run32 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram412_left : Option (Grid 12) := box27686_3_gram412_leftRows.map Grid.ofRows
private theorem box27686_3_gram412_left_eq : splitChild? row27686Orientation.signs box27686_3_gram412_run32 0 0 1 10 (38880622799189) false = box27686_3_gram412_left := by decide +kernel

private def box27686_3_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram412_run32 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram412_right : Option (Grid 12) := box27686_3_gram412_rightRows.map Grid.ofRows
private theorem box27686_3_gram412_right_eq : splitChild? row27686Orientation.signs box27686_3_gram412_run32 0 0 1 10 (38880622799189) true = box27686_3_gram412_right := by decide +kernel

private def box27686_3_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram412_left.bind (run row27686Orientation.signs 32 0x536252415421532121303210638742873287218782b65286b2768673857352736372763254a1b781a4816371849098406187b794b1849783b1836372763284a1408163718490984084a7618782738073765387a175a1a4718490))).map Grid.toRows)
private def box27686_3_gram413_run0 : Option (Grid 12) := box27686_3_gram413_run0Rows.map Grid.ofRows
private theorem box27686_3_gram413_run0_eq : (box27686_3_gram412_left.bind (run row27686Orientation.signs 32 0x536252415421532121303210638742873287218782b65286b2768673857352736372763254a1b781a4816371849098406187b794b1849783b1836372763284a1408163718490984084a7618782738073765387a175a1a4718490)) = box27686_3_gram413_run0 := by decide +kernel

private def box27686_3_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram413_run0.bind (run row27686Orientation.signs 13 0x536252415421532121303210638742873287218782b65286b276))).map Grid.toRows)
private def box27686_3_gram413_run32 : Option (Grid 12) := box27686_3_gram413_run32Rows.map Grid.ofRows
private theorem box27686_3_gram413_run32_eq : (box27686_3_gram413_run0.bind (run row27686Orientation.signs 13 0x536252415421532121303210638742873287218782b65286b276)) = box27686_3_gram413_run32 := by decide +kernel

private theorem box27686_3_gram413_run : box27686_3_gram412_left.bind (run row27686Orientation.signs 45 0x536252415421532121303210638742873287218782b65286b2768673857352736372763254a1b781a4816371849098406187b794b1849783b1836372763284a1408163718490984084a7618782738073765387a175a1a4718490) = box27686_3_gram413_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x536252415421532121303210638742873287218782b65286b2768673857352736372763254a1b781a4816371849098406187b794b1849783b1836372763284a1408163718490984084a7618782738073765387a175a1a4718490 box27686_3_gram413_run0_eq (box27686_3_gram413_run32_eq)

def box27686_3_gram413 : Tree 12 := .close 45 0x536252415421532121303210638742873287218782b65286b2768673857352736372763254a1b781a4816371849098406187b794b1849783b1836372763284a1408163718490984084a7618782738073765387a175a1a4718490
private theorem box27686_3_gram413_checked : box27686_3_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram413_run (by decide +kernel)

private def box27686_3_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram412_right.bind (run row27686Orientation.signs 28 0xa1626152a6516187528661a58673a672763263a8a621862186a5a65363526152a68585735273867285a185715371827387a175a1a371a271))).map Grid.toRows)
private def box27686_3_gram414_run0 : Option (Grid 12) := box27686_3_gram414_run0Rows.map Grid.ofRows
private theorem box27686_3_gram414_run0_eq : (box27686_3_gram412_right.bind (run row27686Orientation.signs 28 0xa1626152a6516187528661a58673a672763263a8a621862186a5a65363526152a68585735273867285a185715371827387a175a1a371a271)) = box27686_3_gram414_run0 := by decide +kernel

private theorem box27686_3_gram414_run : box27686_3_gram412_right.bind (run row27686Orientation.signs 28 0xa1626152a6516187528661a58673a672763263a8a621862186a5a65363526152a68585735273867285a185715371827387a175a1a371a271) = box27686_3_gram414_run0 :=
  box27686_3_gram414_run0_eq

def box27686_3_gram414 : Tree 12 := .close 28 0xa1626152a6516187528661a58673a672763263a8a621862186a5a65363526152a68585735273867285a185715371827387a175a1a371a271
private theorem box27686_3_gram414_checked : box27686_3_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram414_run (by decide +kernel)

def box27686_3_gram412 : Tree 12 := .split 33 0x637232107653637221303210765363727032213032102130321076536372213032109830213032102173765363723210817321737653637287a175a1847121303210 1 10 (38880622799189) box27686_3_gram413 box27686_3_gram414
private theorem box27686_3_gram412_checked : box27686_3_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram412_run box27686_3_gram412_left_eq box27686_3_gram412_right_eq box27686_3_gram413_checked box27686_3_gram414_checked

def box27686_3_gram410 : Tree 12 := .split 8 0x817321738073703287a1213081733270 1 7 (-38880622799190) box27686_3_gram411 box27686_3_gram412
private theorem box27686_3_gram410_checked : box27686_3_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram408_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram410_run box27686_3_gram410_left_eq box27686_3_gram410_right_eq box27686_3_gram411_checked box27686_3_gram412_checked

def box27686_3_gram408 : Tree 12 := .split 1 0x87a1 3 7 (34890056494875) box27686_3_gram409 box27686_3_gram410
theorem box27686_3_gram408_checked : box27686_3_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram407_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram408_run box27686_3_gram408_left_eq box27686_3_gram408_right_eq box27686_3_gram409_checked box27686_3_gram410_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
