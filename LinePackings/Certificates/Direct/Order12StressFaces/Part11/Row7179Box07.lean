module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box7179_7_start : Option (Grid 12) := box7179_7_startRows.map Grid.ofRows
private theorem box7179_7_start_eq : (some (angleStart row7179Pattern row7179Cuts (206373934487043, 206743370393976))) = box7179_7_start := by decide +kernel

private def box7179_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_start.bind (run row7179Orientation.signs 12 0x536121705163b062403153a8b286b285826551a4a183a073))).map Grid.toRows)
private def box7179_7_gram0_run0 : Option (Grid 12) := box7179_7_gram0_run0Rows.map Grid.ofRows
private theorem box7179_7_gram0_run0_eq : (box7179_7_start.bind (run row7179Orientation.signs 12 0x536121705163b062403153a8b286b285826551a4a183a073)) = box7179_7_gram0_run0 := by decide +kernel

private theorem box7179_7_gram0_run : box7179_7_start.bind (run row7179Orientation.signs 12 0x536121705163b062403153a8b286b285826551a4a183a073) = box7179_7_gram0_run0 :=
  box7179_7_gram0_run0_eq

private def box7179_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_7_gram0_run0 0 0 3 5 (-111307206870217) false).map Grid.toRows)
private def box7179_7_gram0_left : Option (Grid 12) := box7179_7_gram0_leftRows.map Grid.ofRows
private theorem box7179_7_gram0_left_eq : splitChild? row7179Orientation.signs box7179_7_gram0_run0 0 0 3 5 (-111307206870217) false = box7179_7_gram0_left := by decide +kernel

private def box7179_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_7_gram0_run0 0 0 3 5 (-111307206870217) true).map Grid.toRows)
private def box7179_7_gram0_right : Option (Grid 12) := box7179_7_gram0_rightRows.map Grid.ofRows
private theorem box7179_7_gram0_right_eq : splitChild? row7179Orientation.signs box7179_7_gram0_run0 0 0 3 5 (-111307206870217) true = box7179_7_gram0_right := by decide +kernel

private def box7179_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram0_left.bind (run row7179Orientation.signs 8 0x51835163538153618175518351638753))).map Grid.toRows)
private def box7179_7_gram1_run0 : Option (Grid 12) := box7179_7_gram1_run0Rows.map Grid.ofRows
private theorem box7179_7_gram1_run0_eq : (box7179_7_gram0_left.bind (run row7179Orientation.signs 8 0x51835163538153618175518351638753)) = box7179_7_gram1_run0 := by decide +kernel

private theorem box7179_7_gram1_run : box7179_7_gram0_left.bind (run row7179Orientation.signs 8 0x51835163538153618175518351638753) = box7179_7_gram1_run0 :=
  box7179_7_gram1_run0_eq

def box7179_7_gram1 : Tree 12 := .close 8 0x51835163538153618175518351638753
private theorem box7179_7_gram1_checked : box7179_7_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_7_gram1_run (by decide +kernel)

private def box7179_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram0_right.bind (run row7179Orientation.signs 3 0xb375a0833210))).map Grid.toRows)
private def box7179_7_gram2_run0 : Option (Grid 12) := box7179_7_gram2_run0Rows.map Grid.ofRows
private theorem box7179_7_gram2_run0_eq : (box7179_7_gram0_right.bind (run row7179Orientation.signs 3 0xb375a0833210)) = box7179_7_gram2_run0 := by decide +kernel

private theorem box7179_7_gram2_run : box7179_7_gram0_right.bind (run row7179Orientation.signs 3 0xb375a0833210) = box7179_7_gram2_run0 :=
  box7179_7_gram2_run0_eq

private def box7179_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_7_gram2_run0 0 0 2 3 (81846333804588) false).map Grid.toRows)
private def box7179_7_gram2_left : Option (Grid 12) := box7179_7_gram2_leftRows.map Grid.ofRows
private theorem box7179_7_gram2_left_eq : splitChild? row7179Orientation.signs box7179_7_gram2_run0 0 0 2 3 (81846333804588) false = box7179_7_gram2_left := by decide +kernel

private def box7179_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_7_gram2_run0 0 0 2 3 (81846333804588) true).map Grid.toRows)
private def box7179_7_gram2_right : Option (Grid 12) := box7179_7_gram2_rightRows.map Grid.ofRows
private theorem box7179_7_gram2_right_eq : splitChild? row7179Orientation.signs box7179_7_gram2_run0 0 0 2 3 (81846333804588) true = box7179_7_gram2_right := by decide +kernel

private def box7179_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram2_left.bind (run row7179Orientation.signs 32 0x518686a381636521a680a6b75186652121304210518686a38163ba53326176216521a680b38061302130a6b75186b086b86586a38163ba536032326176216521a680b38061302130a6b75186b086b86586a36032326176216521a68061302130a6b75186a086ba536032326176216521b38061302130a6b7b086b8658673603232617621652161302163ba5360323261))).map Grid.toRows)
private def box7179_7_gram3_run0 : Option (Grid 12) := box7179_7_gram3_run0Rows.map Grid.ofRows
private theorem box7179_7_gram3_run0_eq : (box7179_7_gram2_left.bind (run row7179Orientation.signs 32 0x518686a381636521a680a6b75186652121304210518686a38163ba53326176216521a680b38061302130a6b75186b086b86586a38163ba536032326176216521a680b38061302130a6b75186b086b86586a36032326176216521a68061302130a6b75186a086ba536032326176216521b38061302130a6b7b086b8658673603232617621652161302163ba5360323261)) = box7179_7_gram3_run0 := by decide +kernel

private def box7179_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram3_run0.bind (run row7179Orientation.signs 32 0x518686a381636521a680a6b75186652121304210518686a38163ba53326176216521a680b38061302130a6b75186b086b86586a38163ba536032326176216521a680b38061302130a6b75186b086b865))).map Grid.toRows)
private def box7179_7_gram3_run32 : Option (Grid 12) := box7179_7_gram3_run32Rows.map Grid.ofRows
private theorem box7179_7_gram3_run32_eq : (box7179_7_gram3_run0.bind (run row7179Orientation.signs 32 0x518686a381636521a680a6b75186652121304210518686a38163ba53326176216521a680b38061302130a6b75186b086b86586a38163ba536032326176216521a680b38061302130a6b75186b086b865)) = box7179_7_gram3_run32 := by decide +kernel

private def box7179_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram3_run32.bind (run row7179Orientation.signs 8 0x518686a381636521a680a6b751866521))).map Grid.toRows)
private def box7179_7_gram3_run64 : Option (Grid 12) := box7179_7_gram3_run64Rows.map Grid.ofRows
private theorem box7179_7_gram3_run64_eq : (box7179_7_gram3_run32.bind (run row7179Orientation.signs 8 0x518686a381636521a680a6b751866521)) = box7179_7_gram3_run64 := by decide +kernel

private theorem box7179_7_gram3_run : box7179_7_gram2_left.bind (run row7179Orientation.signs 72 0x518686a381636521a680a6b75186652121304210518686a38163ba53326176216521a680b38061302130a6b75186b086b86586a38163ba536032326176216521a680b38061302130a6b75186b086b86586a36032326176216521a68061302130a6b75186a086ba536032326176216521b38061302130a6b7b086b8658673603232617621652161302163ba5360323261) = box7179_7_gram3_run64 :=
  run_from_eq row7179Orientation.signs 32 40 0x518686a381636521a680a6b75186652121304210518686a38163ba53326176216521a680b38061302130a6b75186b086b86586a38163ba536032326176216521a680b38061302130a6b75186b086b86586a36032326176216521a68061302130a6b75186a086ba536032326176216521b38061302130a6b7b086b8658673603232617621652161302163ba5360323261 box7179_7_gram3_run0_eq (run_from_eq row7179Orientation.signs 32 8 0x518686a381636521a680a6b75186652121304210518686a38163ba53326176216521a680b38061302130a6b75186b086b86586a38163ba536032326176216521a680b38061302130a6b75186b086b865 box7179_7_gram3_run32_eq (box7179_7_gram3_run64_eq))

private def box7179_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_7_gram3_run64 0 0 3 5 (-81305482898274) false).map Grid.toRows)
private def box7179_7_gram3_left : Option (Grid 12) := box7179_7_gram3_leftRows.map Grid.ofRows
private theorem box7179_7_gram3_left_eq : splitChild? row7179Orientation.signs box7179_7_gram3_run64 0 0 3 5 (-81305482898274) false = box7179_7_gram3_left := by decide +kernel

private def box7179_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_7_gram3_run64 0 0 3 5 (-81305482898274) true).map Grid.toRows)
private def box7179_7_gram3_right : Option (Grid 12) := box7179_7_gram3_rightRows.map Grid.ofRows
private theorem box7179_7_gram3_right_eq : splitChild? row7179Orientation.signs box7179_7_gram3_run64 0 0 3 5 (-81305482898274) true = box7179_7_gram3_right := by decide +kernel

private def box7179_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram3_left.bind (run row7179Orientation.signs 32 0xa15454a351a3a1635461a641643064b9b4a996b8ba5354a196514051a941643140314321431095b8a6b79586508642a5a285b865b3658265916591a4a15486a3a1834051652196b895b85086a875a375518386735163ba5387536521))).map Grid.toRows)
private def box7179_7_gram4_run0 : Option (Grid 12) := box7179_7_gram4_run0Rows.map Grid.ofRows
private theorem box7179_7_gram4_run0_eq : (box7179_7_gram3_left.bind (run row7179Orientation.signs 32 0xa15454a351a3a1635461a641643064b9b4a996b8ba5354a196514051a941643140314321431095b8a6b79586508642a5a285b865b3658265916591a4a15486a3a1834051652196b895b85086a875a375518386735163ba5387536521)) = box7179_7_gram4_run0 := by decide +kernel

private def box7179_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram4_run0.bind (run row7179Orientation.signs 14 0xa15454a351a3a1635461a641643064b9b4a996b8ba5354a196514051))).map Grid.toRows)
private def box7179_7_gram4_run32 : Option (Grid 12) := box7179_7_gram4_run32Rows.map Grid.ofRows
private theorem box7179_7_gram4_run32_eq : (box7179_7_gram4_run0.bind (run row7179Orientation.signs 14 0xa15454a351a3a1635461a641643064b9b4a996b8ba5354a196514051)) = box7179_7_gram4_run32 := by decide +kernel

private theorem box7179_7_gram4_run : box7179_7_gram3_left.bind (run row7179Orientation.signs 46 0xa15454a351a3a1635461a641643064b9b4a996b8ba5354a196514051a941643140314321431095b8a6b79586508642a5a285b865b3658265916591a4a15486a3a1834051652196b895b85086a875a375518386735163ba5387536521) = box7179_7_gram4_run32 :=
  run_from_eq row7179Orientation.signs 32 14 0xa15454a351a3a1635461a641643064b9b4a996b8ba5354a196514051a941643140314321431095b8a6b79586508642a5a285b865b3658265916591a4a15486a3a1834051652196b895b85086a875a375518386735163ba5387536521 box7179_7_gram4_run0_eq (box7179_7_gram4_run32_eq)

def box7179_7_gram4 : Tree 12 := .close 46 0xa15454a351a3a1635461a641643064b9b4a996b8ba5354a196514051a941643140314321431095b8a6b79586508642a5a285b865b3658265916591a4a15486a3a1834051652196b895b85086a875a375518386735163ba5387536521
private theorem box7179_7_gram4_checked : box7179_7_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box7179_7_gram4_run (by decide +kernel)

private def box7179_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram3_right.bind (run row7179Orientation.signs 2 0x90878753))).map Grid.toRows)
private def box7179_7_gram5_run0 : Option (Grid 12) := box7179_7_gram5_run0Rows.map Grid.ofRows
private theorem box7179_7_gram5_run0_eq : (box7179_7_gram3_right.bind (run row7179Orientation.signs 2 0x90878753)) = box7179_7_gram5_run0 := by decide +kernel

private theorem box7179_7_gram5_run : box7179_7_gram3_right.bind (run row7179Orientation.signs 2 0x90878753) = box7179_7_gram5_run0 :=
  box7179_7_gram5_run0_eq

def box7179_7_gram5 : Tree 12 := .close 2 0x90878753
private theorem box7179_7_gram5_checked : box7179_7_gram5.checkToFrom row7179Orientation.signs (fun _ => false) box7179_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box7179_7_gram5_run (by decide +kernel)

def box7179_7_gram3 : Tree 12 := .split 72 0x518686a381636521a680a6b75186652121304210518686a38163ba53326176216521a680b38061302130a6b75186b086b86586a38163ba536032326176216521a680b38061302130a6b75186b086b86586a36032326176216521a68061302130a6b75186a086ba536032326176216521b38061302130a6b7b086b8658673603232617621652161302163ba5360323261 3 5 (-81305482898274) box7179_7_gram4 box7179_7_gram5
private theorem box7179_7_gram3_checked : box7179_7_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box7179_7_gram3_run box7179_7_gram3_left_eq box7179_7_gram3_right_eq box7179_7_gram4_checked box7179_7_gram5_checked

private def box7179_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram2_right.bind (run row7179Orientation.signs 32 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b865826591657183b083a0838673b37240316521432187b021304210321096b895b8a6b7b2865186b08642a5a285a875b8658265b08386737063ba53b372603243714031762165217421b3808270873021304210321087b6b2865186b08642a5a285b8658265867381737063713251326032437176216521827021303210713251322130))).map Grid.toRows)
private def box7179_7_gram6_run0 : Option (Grid 12) := box7179_7_gram6_run0Rows.map Grid.ofRows
private theorem box7179_7_gram6_run0_eq : (box7179_7_gram2_right.bind (run row7179Orientation.signs 32 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b865826591657183b083a0838673b37240316521432187b021304210321096b895b8a6b7b2865186b08642a5a285a875b8658265b08386737063ba53b372603243714031762165217421b3808270873021304210321087b6b2865186b08642a5a285b8658265867381737063713251326032437176216521827021303210713251322130)) = box7179_7_gram6_run0 := by decide +kernel

private def box7179_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram6_run0.bind (run row7179Orientation.signs 32 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b865826591657183b083a0838673b37240316521432187b021304210321096b895b8a6b7b2865186b08642a5a285a875b8658265b08386737063ba53b372603243714031))).map Grid.toRows)
private def box7179_7_gram6_run32 : Option (Grid 12) := box7179_7_gram6_run32Rows.map Grid.ofRows
private theorem box7179_7_gram6_run32_eq : (box7179_7_gram6_run0.bind (run row7179Orientation.signs 32 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b865826591657183b083a0838673b37240316521432187b021304210321096b895b8a6b7b2865186b08642a5a285a875b8658265b08386737063ba53b372603243714031)) = box7179_7_gram6_run32 := by decide +kernel

private def box7179_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram6_run32.bind (run row7179Orientation.signs 32 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b8658265))).map Grid.toRows)
private def box7179_7_gram6_run64 : Option (Grid 12) := box7179_7_gram6_run64Rows.map Grid.ofRows
private theorem box7179_7_gram6_run64_eq : (box7179_7_gram6_run32.bind (run row7179Orientation.signs 32 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b8658265)) = box7179_7_gram6_run64 := by decide +kernel

private def box7179_7_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_7_gram6_run64.bind (run row7179Orientation.signs 18 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265))).map Grid.toRows)
private def box7179_7_gram6_run96 : Option (Grid 12) := box7179_7_gram6_run96Rows.map Grid.ofRows
private theorem box7179_7_gram6_run96_eq : (box7179_7_gram6_run64.bind (run row7179Orientation.signs 18 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265)) = box7179_7_gram6_run96 := by decide +kernel

private theorem box7179_7_gram6_run : box7179_7_gram2_right.bind (run row7179Orientation.signs 114 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b865826591657183b083a0838673b37240316521432187b021304210321096b895b8a6b7b2865186b08642a5a285a875b8658265b08386737063ba53b372603243714031762165217421b3808270873021304210321087b6b2865186b08642a5a285b8658265867381737063713251326032437176216521827021303210713251322130) = box7179_7_gram6_run96 :=
  run_from_eq row7179Orientation.signs 32 82 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b865826591657183b083a0838673b37240316521432187b021304210321096b895b8a6b7b2865186b08642a5a285a875b8658265b08386737063ba53b372603243714031762165217421b3808270873021304210321087b6b2865186b08642a5a285b8658265867381737063713251326032437176216521827021303210713251322130 box7179_7_gram6_run0_eq (run_from_eq row7179Orientation.signs 32 50 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b865826591657183b083a0838673b37240316521432187b021304210321096b895b8a6b7b2865186b08642a5a285a875b8658265b08386737063ba53b372603243714031 box7179_7_gram6_run32_eq (run_from_eq row7179Orientation.signs 32 18 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b8658265 box7179_7_gram6_run64_eq (box7179_7_gram6_run96_eq)))

def box7179_7_gram6 : Tree 12 := .close 114 0x8641842184b0b470423064b996b896a8a6b7b08640b574a542a5a285a875b86584658265b05454a386738173a9439372506264527132a941924172314031762165215421432187b0a680b48042302130421032105186b086a08642a5a285a875b865826591657183b083a0838673b37240316521432187b021304210321096b895b8a6b7b2865186b08642a5a285a875b8658265b08386737063ba53b372603243714031762165217421b3808270873021304210321087b6b2865186b08642a5a285b8658265867381737063713251326032437176216521827021303210713251322130
private theorem box7179_7_gram6_checked : box7179_7_gram6.checkToFrom row7179Orientation.signs (fun _ => false) box7179_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_7_gram6_run (by decide +kernel)

def box7179_7_gram2 : Tree 12 := .split 3 0xb375a0833210 2 3 (81846333804588) box7179_7_gram3 box7179_7_gram6
private theorem box7179_7_gram2_checked : box7179_7_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_7_gram2_run box7179_7_gram2_left_eq box7179_7_gram2_right_eq box7179_7_gram3_checked box7179_7_gram6_checked

def box7179_7_gram0 : Tree 12 := .split 12 0x536121705163b062403153a8b286b285826551a4a183a073 3 5 (-111307206870217) box7179_7_gram1 box7179_7_gram2
private theorem box7179_7_gram0_checked : box7179_7_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_7_start = true :=
  Tree.checkToFrom_split_eq box7179_7_gram0_run box7179_7_gram0_left_eq box7179_7_gram0_right_eq box7179_7_gram1_checked box7179_7_gram2_checked

def box7179_7 : CoherenceTree 12 := .box box7179_7_gram0

theorem box7179_7_checked : box7179_7.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box7179_7_gram0)
    box7179_7_start_eq box7179_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
