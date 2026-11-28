module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.Bounds

/-! # Gram checks for row 20987 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram40_left.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_8_gram41_run0 : Option (Grid 12) := box20987_8_gram41_run0Rows.map Grid.ofRows
private theorem box20987_8_gram41_run0_eq : (box20987_8_gram40_left.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_8_gram41_run0 := by decide +kernel

private theorem box20987_8_gram41_run : box20987_8_gram40_left.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_8_gram41_run0 :=
  box20987_8_gram41_run0_eq

private def box20987_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram41_run0 0 0 0 7 (105063828678470) false).map Grid.toRows)
private def box20987_8_gram41_left : Option (Grid 12) := box20987_8_gram41_leftRows.map Grid.ofRows
private theorem box20987_8_gram41_left_eq : splitChild? row20987Orientation.signs box20987_8_gram41_run0 0 0 0 7 (105063828678470) false = box20987_8_gram41_left := by decide +kernel

private def box20987_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram41_run0 0 0 0 7 (105063828678470) true).map Grid.toRows)
private def box20987_8_gram41_right : Option (Grid 12) := box20987_8_gram41_rightRows.map Grid.ofRows
private theorem box20987_8_gram41_right_eq : splitChild? row20987Orientation.signs box20987_8_gram41_run0 0 0 0 7 (105063828678470) true = box20987_8_gram41_right := by decide +kernel

private def box20987_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram41_left.bind (run row20987Orientation.signs 32 0xa795a785a765a5846574a764a5738573845365436372a76287b153717640b140714085b9a7b8a3b8a48697b587b584b5735486738573817384636372605287b186b1537187b0b670b4705470b37032707640b5407540634085b965745074735471547054b45365436052b57153415041657054707540b130b1756574547150717541b3707640734071407130))).map Grid.toRows)
private def box20987_8_gram42_run0 : Option (Grid 12) := box20987_8_gram42_run0Rows.map Grid.ofRows
private theorem box20987_8_gram42_run0_eq : (box20987_8_gram41_left.bind (run row20987Orientation.signs 32 0xa795a785a765a5846574a764a5738573845365436372a76287b153717640b140714085b9a7b8a3b8a48697b587b584b5735486738573817384636372605287b186b1537187b0b670b4705470b37032707640b5407540634085b965745074735471547054b45365436052b57153415041657054707540b130b1756574547150717541b3707640734071407130)) = box20987_8_gram42_run0 := by decide +kernel

private def box20987_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram42_run0.bind (run row20987Orientation.signs 32 0xa795a785a765a5846574a764a5738573845365436372a76287b153717640b140714085b9a7b8a3b8a48697b587b584b5735486738573817384636372605287b186b1537187b0b670b4705470))).map Grid.toRows)
private def box20987_8_gram42_run32 : Option (Grid 12) := box20987_8_gram42_run32Rows.map Grid.ofRows
private theorem box20987_8_gram42_run32_eq : (box20987_8_gram42_run0.bind (run row20987Orientation.signs 32 0xa795a785a765a5846574a764a5738573845365436372a76287b153717640b140714085b9a7b8a3b8a48697b587b584b5735486738573817384636372605287b186b1537187b0b670b4705470)) = box20987_8_gram42_run32 := by decide +kernel

private def box20987_8_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram42_run32.bind (run row20987Orientation.signs 6 0xa795a785a765a5846574a764))).map Grid.toRows)
private def box20987_8_gram42_run64 : Option (Grid 12) := box20987_8_gram42_run64Rows.map Grid.ofRows
private theorem box20987_8_gram42_run64_eq : (box20987_8_gram42_run32.bind (run row20987Orientation.signs 6 0xa795a785a765a5846574a764)) = box20987_8_gram42_run64 := by decide +kernel

private theorem box20987_8_gram42_run : box20987_8_gram41_left.bind (run row20987Orientation.signs 70 0xa795a785a765a5846574a764a5738573845365436372a76287b153717640b140714085b9a7b8a3b8a48697b587b584b5735486738573817384636372605287b186b1537187b0b670b4705470b37032707640b5407540634085b965745074735471547054b45365436052b57153415041657054707540b130b1756574547150717541b3707640734071407130) = box20987_8_gram42_run64 :=
  run_from_eq row20987Orientation.signs 32 38 0xa795a785a765a5846574a764a5738573845365436372a76287b153717640b140714085b9a7b8a3b8a48697b587b584b5735486738573817384636372605287b186b1537187b0b670b4705470b37032707640b5407540634085b965745074735471547054b45365436052b57153415041657054707540b130b1756574547150717541b3707640734071407130 box20987_8_gram42_run0_eq (run_from_eq row20987Orientation.signs 32 6 0xa795a785a765a5846574a764a5738573845365436372a76287b153717640b140714085b9a7b8a3b8a48697b587b584b5735486738573817384636372605287b186b1537187b0b670b4705470 box20987_8_gram42_run32_eq (box20987_8_gram42_run64_eq))

def box20987_8_gram42 : Tree 12 := .close 70 0xa795a785a765a5846574a764a5738573845365436372a76287b153717640b140714085b9a7b8a3b8a48697b587b584b5735486738573817384636372605287b186b1537187b0b670b4705470b37032707640b5407540634085b965745074735471547054b45365436052b57153415041657054707540b130b1756574547150717541b3707640734071407130
private theorem box20987_8_gram42_checked : box20987_8_gram42.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram42_run (by decide +kernel)

private theorem box20987_8_gram43_run : box20987_8_gram41_right.bind (run row20987Orientation.signs 0 0x0) = box20987_8_gram41_right :=
  run_from_zero row20987Orientation.signs 0 box20987_8_gram41_right

private def box20987_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram41_right 0 0 0 11 (153441605857709) false).map Grid.toRows)
private def box20987_8_gram43_left : Option (Grid 12) := box20987_8_gram43_leftRows.map Grid.ofRows
private theorem box20987_8_gram43_left_eq : splitChild? row20987Orientation.signs box20987_8_gram41_right 0 0 0 11 (153441605857709) false = box20987_8_gram43_left := by decide +kernel

private def box20987_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram41_right 0 0 0 11 (153441605857709) true).map Grid.toRows)
private def box20987_8_gram43_right : Option (Grid 12) := box20987_8_gram43_rightRows.map Grid.ofRows
private theorem box20987_8_gram43_right_eq : splitChild? row20987Orientation.signs box20987_8_gram41_right 0 0 0 11 (153441605857709) true = box20987_8_gram43_right := by decide +kernel

private def box20987_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram43_left.bind (run row20987Orientation.signs 26 0xb3877364703287b132b0b2707640b130b320b3877364703287b132b0b27063407140b130b3206072703287b032b0b2707640b340))).map Grid.toRows)
private def box20987_8_gram44_run0 : Option (Grid 12) := box20987_8_gram44_run0Rows.map Grid.ofRows
private theorem box20987_8_gram44_run0_eq : (box20987_8_gram43_left.bind (run row20987Orientation.signs 26 0xb3877364703287b132b0b2707640b130b320b3877364703287b132b0b27063407140b130b3206072703287b032b0b2707640b340)) = box20987_8_gram44_run0 := by decide +kernel

private theorem box20987_8_gram44_run : box20987_8_gram43_left.bind (run row20987Orientation.signs 26 0xb3877364703287b132b0b2707640b130b320b3877364703287b132b0b27063407140b130b3206072703287b032b0b2707640b340) = box20987_8_gram44_run0 :=
  box20987_8_gram44_run0_eq

private def box20987_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram44_run0 0 0 0 7 (117449765768410) false).map Grid.toRows)
private def box20987_8_gram44_left : Option (Grid 12) := box20987_8_gram44_leftRows.map Grid.ofRows
private theorem box20987_8_gram44_left_eq : splitChild? row20987Orientation.signs box20987_8_gram44_run0 0 0 0 7 (117449765768410) false = box20987_8_gram44_left := by decide +kernel

private def box20987_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram44_run0 0 0 0 7 (117449765768410) true).map Grid.toRows)
private def box20987_8_gram44_right : Option (Grid 12) := box20987_8_gram44_rightRows.map Grid.ofRows
private theorem box20987_8_gram44_right_eq : splitChild? row20987Orientation.signs box20987_8_gram44_run0 0 0 0 7 (117449765768410) true = box20987_8_gram44_right := by decide +kernel

private def box20987_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram44_left.bind (run row20987Orientation.signs 32 0x81a6a1959175a584857381739753a543753287b186b1b681b13085b993b8b387a486a38691b573648173846387b186b1b6819871b5715471537187b084b0b670b470b370764063406140b430b130b38797b591b591757364817380736072753287b1b571b3703270764073407140b1307130))).map Grid.toRows)
private def box20987_8_gram45_run0 : Option (Grid 12) := box20987_8_gram45_run0Rows.map Grid.ofRows
private theorem box20987_8_gram45_run0_eq : (box20987_8_gram44_left.bind (run row20987Orientation.signs 32 0x81a6a1959175a584857381739753a543753287b186b1b681b13085b993b8b387a486a38691b573648173846387b186b1b6819871b5715471537187b084b0b670b470b370764063406140b430b130b38797b591b591757364817380736072753287b1b571b3703270764073407140b1307130)) = box20987_8_gram45_run0 := by decide +kernel

private def box20987_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram45_run0.bind (run row20987Orientation.signs 25 0x81a6a1959175a584857381739753a543753287b186b1b681b13085b993b8b387a486a38691b573648173846387b186b1b681))).map Grid.toRows)
private def box20987_8_gram45_run32 : Option (Grid 12) := box20987_8_gram45_run32Rows.map Grid.ofRows
private theorem box20987_8_gram45_run32_eq : (box20987_8_gram45_run0.bind (run row20987Orientation.signs 25 0x81a6a1959175a584857381739753a543753287b186b1b681b13085b993b8b387a486a38691b573648173846387b186b1b681)) = box20987_8_gram45_run32 := by decide +kernel

private theorem box20987_8_gram45_run : box20987_8_gram44_left.bind (run row20987Orientation.signs 57 0x81a6a1959175a584857381739753a543753287b186b1b681b13085b993b8b387a486a38691b573648173846387b186b1b6819871b5715471537187b084b0b670b470b370764063406140b430b130b38797b591b591757364817380736072753287b1b571b3703270764073407140b1307130) = box20987_8_gram45_run32 :=
  run_from_eq row20987Orientation.signs 32 25 0x81a6a1959175a584857381739753a543753287b186b1b681b13085b993b8b387a486a38691b573648173846387b186b1b6819871b5715471537187b084b0b670b470b370764063406140b430b130b38797b591b591757364817380736072753287b1b571b3703270764073407140b1307130 box20987_8_gram45_run0_eq (box20987_8_gram45_run32_eq)

def box20987_8_gram45 : Tree 12 := .close 57 0x81a6a1959175a584857381739753a543753287b186b1b681b13085b993b8b387a486a38691b573648173846387b186b1b6819871b5715471537187b084b0b670b470b370764063406140b430b130b38797b591b591757364817380736072753287b1b571b3703270764073407140b1307130
private theorem box20987_8_gram45_checked : box20987_8_gram45.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram45_run (by decide +kernel)

private def box20987_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram44_right.bind (run row20987Orientation.signs 32 0x70527032758150817140321085b9817321738073b532703287b1b58198715371b370b2707140b1302130b320321085b9b38797b591b5917585738173217398b2b5327532703287b182b1b571537182b0b370b2707140b1302130b3203210b3879275817321737532703287b1b27032707140b13071302130b3207320))).map Grid.toRows)
private def box20987_8_gram46_run0 : Option (Grid 12) := box20987_8_gram46_run0Rows.map Grid.ofRows
private theorem box20987_8_gram46_run0_eq : (box20987_8_gram44_right.bind (run row20987Orientation.signs 32 0x70527032758150817140321085b9817321738073b532703287b1b58198715371b370b2707140b1302130b320321085b9b38797b591b5917585738173217398b2b5327532703287b182b1b571537182b0b370b2707140b1302130b3203210b3879275817321737532703287b1b27032707140b13071302130b3207320)) = box20987_8_gram46_run0 := by decide +kernel

private def box20987_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram46_run0.bind (run row20987Orientation.signs 30 0x70527032758150817140321085b9817321738073b532703287b1b58198715371b370b2707140b1302130b320321085b9b38797b591b5917585738173))).map Grid.toRows)
private def box20987_8_gram46_run32 : Option (Grid 12) := box20987_8_gram46_run32Rows.map Grid.ofRows
private theorem box20987_8_gram46_run32_eq : (box20987_8_gram46_run0.bind (run row20987Orientation.signs 30 0x70527032758150817140321085b9817321738073b532703287b1b58198715371b370b2707140b1302130b320321085b9b38797b591b5917585738173)) = box20987_8_gram46_run32 := by decide +kernel

private theorem box20987_8_gram46_run : box20987_8_gram44_right.bind (run row20987Orientation.signs 62 0x70527032758150817140321085b9817321738073b532703287b1b58198715371b370b2707140b1302130b320321085b9b38797b591b5917585738173217398b2b5327532703287b182b1b571537182b0b370b2707140b1302130b3203210b3879275817321737532703287b1b27032707140b13071302130b3207320) = box20987_8_gram46_run32 :=
  run_from_eq row20987Orientation.signs 32 30 0x70527032758150817140321085b9817321738073b532703287b1b58198715371b370b2707140b1302130b320321085b9b38797b591b5917585738173217398b2b5327532703287b182b1b571537182b0b370b2707140b1302130b3203210b3879275817321737532703287b1b27032707140b13071302130b3207320 box20987_8_gram46_run0_eq (box20987_8_gram46_run32_eq)

def box20987_8_gram46 : Tree 12 := .close 62 0x70527032758150817140321085b9817321738073b532703287b1b58198715371b370b2707140b1302130b320321085b9b38797b591b5917585738173217398b2b5327532703287b182b1b571537182b0b370b2707140b1302130b3203210b3879275817321737532703287b1b27032707140b13071302130b3207320
private theorem box20987_8_gram46_checked : box20987_8_gram46.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box20987_8_gram46_run (by decide +kernel)

def box20987_8_gram44 : Tree 12 := .split 26 0xb3877364703287b132b0b2707640b130b320b3877364703287b132b0b27063407140b130b3206072703287b032b0b2707640b340 0 7 (117449765768410) box20987_8_gram45 box20987_8_gram46
private theorem box20987_8_gram44_checked : box20987_8_gram44.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box20987_8_gram44_run box20987_8_gram44_left_eq box20987_8_gram44_right_eq box20987_8_gram45_checked box20987_8_gram46_checked

private def box20987_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram43_right.bind (run row20987Orientation.signs 25 0x85b96072703232b0b2707640b3877364b573703287b132b0b27063407140b130b32073646072703287b0b27032707640b340))).map Grid.toRows)
private def box20987_8_gram47_run0 : Option (Grid 12) := box20987_8_gram47_run0Rows.map Grid.ofRows
private theorem box20987_8_gram47_run0_eq : (box20987_8_gram43_right.bind (run row20987Orientation.signs 25 0x85b96072703232b0b2707640b3877364b573703287b132b0b27063407140b130b32073646072703287b0b27032707640b340)) = box20987_8_gram47_run0 := by decide +kernel

private theorem box20987_8_gram47_run : box20987_8_gram43_right.bind (run row20987Orientation.signs 25 0x85b96072703232b0b2707640b3877364b573703287b132b0b27063407140b130b32073646072703287b0b27032707640b340) = box20987_8_gram47_run0 :=
  box20987_8_gram47_run0_eq

private def box20987_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram47_run0 0 0 0 7 (117473743785555) false).map Grid.toRows)
private def box20987_8_gram47_left : Option (Grid 12) := box20987_8_gram47_leftRows.map Grid.ofRows
private theorem box20987_8_gram47_left_eq : splitChild? row20987Orientation.signs box20987_8_gram47_run0 0 0 0 7 (117473743785555) false = box20987_8_gram47_left := by decide +kernel

private def box20987_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram47_run0 0 0 0 7 (117473743785555) true).map Grid.toRows)
private def box20987_8_gram47_right : Option (Grid 12) := box20987_8_gram47_rightRows.map Grid.ofRows
private theorem box20987_8_gram47_right_eq : splitChild? row20987Orientation.signs box20987_8_gram47_run0 0 0 0 7 (117473743785555) true = box20987_8_gram47_right := by decide +kernel

private def box20987_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram47_left.bind (run row20987Orientation.signs 32 0xa875a7656574a793a593a57385739753756287b165b1b681b5815471937153719751b140b430b13085b993b891b8b387a38697b591b56574a7647364987381739753753287b186b1b6818671b57193715371b670b470b370764063406140b430b13093b893b7b38798b597b591b591757364857381736072753287b1b57154715371b3703270764073407140b1307130b320))).map Grid.toRows)
private def box20987_8_gram48_run0 : Option (Grid 12) := box20987_8_gram48_run0Rows.map Grid.ofRows
private theorem box20987_8_gram48_run0_eq : (box20987_8_gram47_left.bind (run row20987Orientation.signs 32 0xa875a7656574a793a593a57385739753756287b165b1b681b5815471937153719751b140b430b13085b993b891b8b387a38697b591b56574a7647364987381739753753287b186b1b6818671b57193715371b670b470b370764063406140b430b13093b893b7b38798b597b591b591757364857381736072753287b1b57154715371b3703270764073407140b1307130b320)) = box20987_8_gram48_run0 := by decide +kernel

private def box20987_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram48_run0.bind (run row20987Orientation.signs 32 0xa875a7656574a793a593a57385739753756287b165b1b681b5815471937153719751b140b430b13085b993b891b8b387a38697b591b56574a7647364987381739753753287b186b1b6818671b57193715371))).map Grid.toRows)
private def box20987_8_gram48_run32 : Option (Grid 12) := box20987_8_gram48_run32Rows.map Grid.ofRows
private theorem box20987_8_gram48_run32_eq : (box20987_8_gram48_run0.bind (run row20987Orientation.signs 32 0xa875a7656574a793a593a57385739753756287b165b1b681b5815471937153719751b140b430b13085b993b891b8b387a38697b591b56574a7647364987381739753753287b186b1b6818671b57193715371)) = box20987_8_gram48_run32 := by decide +kernel

private def box20987_8_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram48_run32.bind (run row20987Orientation.signs 9 0xa875a7656574a793a593a573857397537562))).map Grid.toRows)
private def box20987_8_gram48_run64 : Option (Grid 12) := box20987_8_gram48_run64Rows.map Grid.ofRows
private theorem box20987_8_gram48_run64_eq : (box20987_8_gram48_run32.bind (run row20987Orientation.signs 9 0xa875a7656574a793a593a573857397537562)) = box20987_8_gram48_run64 := by decide +kernel

private theorem box20987_8_gram48_run : box20987_8_gram47_left.bind (run row20987Orientation.signs 73 0xa875a7656574a793a593a57385739753756287b165b1b681b5815471937153719751b140b430b13085b993b891b8b387a38697b591b56574a7647364987381739753753287b186b1b6818671b57193715371b670b470b370764063406140b430b13093b893b7b38798b597b591b591757364857381736072753287b1b57154715371b3703270764073407140b1307130b320) = box20987_8_gram48_run64 :=
  run_from_eq row20987Orientation.signs 32 41 0xa875a7656574a793a593a57385739753756287b165b1b681b5815471937153719751b140b430b13085b993b891b8b387a38697b591b56574a7647364987381739753753287b186b1b6818671b57193715371b670b470b370764063406140b430b13093b893b7b38798b597b591b591757364857381736072753287b1b57154715371b3703270764073407140b1307130b320 box20987_8_gram48_run0_eq (run_from_eq row20987Orientation.signs 32 9 0xa875a7656574a793a593a57385739753756287b165b1b681b5815471937153719751b140b430b13085b993b891b8b387a38697b591b56574a7647364987381739753753287b186b1b6818671b57193715371 box20987_8_gram48_run32_eq (box20987_8_gram48_run64_eq))

def box20987_8_gram48 : Tree 12 := .close 73 0xa875a7656574a793a593a57385739753756287b165b1b681b5815471937153719751b140b430b13085b993b891b8b387a38697b591b56574a7647364987381739753753287b186b1b6818671b57193715371b670b470b370764063406140b430b13093b893b7b38798b597b591b591757364857381736072753287b1b57154715371b3703270764073407140b1307130b320
private theorem box20987_8_gram48_checked : box20987_8_gram48.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram48_run (by decide +kernel)

private def box20987_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram47_right.bind (run row20987Orientation.signs 32 0x81a6a195a584a57385738473a7638463753287b1547153716340b130321085b991b8b387a486a38684738173217384636072753287b186b1b68198718671b571b6707640634071406140b1302130b320b38797b591b59175a78381736072703287b1b571b270327076407140b1307130b3207320))).map Grid.toRows)
private def box20987_8_gram49_run0 : Option (Grid 12) := box20987_8_gram49_run0Rows.map Grid.ofRows
private theorem box20987_8_gram49_run0_eq : (box20987_8_gram47_right.bind (run row20987Orientation.signs 32 0x81a6a195a584a57385738473a7638463753287b1547153716340b130321085b991b8b387a486a38684738173217384636072753287b186b1b68198718671b571b6707640634071406140b1302130b320b38797b591b59175a78381736072703287b1b571b270327076407140b1307130b3207320)) = box20987_8_gram49_run0 := by decide +kernel

private def box20987_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram49_run0.bind (run row20987Orientation.signs 26 0x81a6a195a584a57385738473a7638463753287b1547153716340b130321085b991b8b387a486a386847381732173846360727532))).map Grid.toRows)
private def box20987_8_gram49_run32 : Option (Grid 12) := box20987_8_gram49_run32Rows.map Grid.ofRows
private theorem box20987_8_gram49_run32_eq : (box20987_8_gram49_run0.bind (run row20987Orientation.signs 26 0x81a6a195a584a57385738473a7638463753287b1547153716340b130321085b991b8b387a486a386847381732173846360727532)) = box20987_8_gram49_run32 := by decide +kernel

private theorem box20987_8_gram49_run : box20987_8_gram47_right.bind (run row20987Orientation.signs 58 0x81a6a195a584a57385738473a7638463753287b1547153716340b130321085b991b8b387a486a38684738173217384636072753287b186b1b68198718671b571b6707640634071406140b1302130b320b38797b591b59175a78381736072703287b1b571b270327076407140b1307130b3207320) = box20987_8_gram49_run32 :=
  run_from_eq row20987Orientation.signs 32 26 0x81a6a195a584a57385738473a7638463753287b1547153716340b130321085b991b8b387a486a38684738173217384636072753287b186b1b68198718671b571b6707640634071406140b1302130b320b38797b591b59175a78381736072703287b1b571b270327076407140b1307130b3207320 box20987_8_gram49_run0_eq (box20987_8_gram49_run32_eq)

def box20987_8_gram49 : Tree 12 := .close 58 0x81a6a195a584a57385738473a7638463753287b1547153716340b130321085b991b8b387a486a38684738173217384636072753287b186b1b68198718671b571b6707640634071406140b1302130b320b38797b591b59175a78381736072703287b1b571b270327076407140b1307130b3207320
private theorem box20987_8_gram49_checked : box20987_8_gram49.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box20987_8_gram49_run (by decide +kernel)

def box20987_8_gram47 : Tree 12 := .split 25 0x85b96072703232b0b2707640b3877364b573703287b132b0b27063407140b130b32073646072703287b0b27032707640b340 0 7 (117473743785555) box20987_8_gram48 box20987_8_gram49
private theorem box20987_8_gram47_checked : box20987_8_gram47.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram47_run box20987_8_gram47_left_eq box20987_8_gram47_right_eq box20987_8_gram48_checked box20987_8_gram49_checked

def box20987_8_gram43 : Tree 12 := .split 0 0x0 0 11 (153441605857709) box20987_8_gram44 box20987_8_gram47
private theorem box20987_8_gram43_checked : box20987_8_gram43.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram43_run box20987_8_gram43_left_eq box20987_8_gram43_right_eq box20987_8_gram44_checked box20987_8_gram47_checked

def box20987_8_gram41 : Tree 12 := .split 2 0xb672b270 0 7 (105063828678470) box20987_8_gram42 box20987_8_gram43
theorem box20987_8_gram41_checked : box20987_8_gram41.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box20987_8_gram41_run box20987_8_gram41_left_eq box20987_8_gram41_right_eq box20987_8_gram42_checked box20987_8_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
