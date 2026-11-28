module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.Bounds

/-! # Gram checks for row 6980 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram34_left.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b062536182616531843160315031b586b386b286b18681658673516387537653615365315431))).map Grid.toRows)
private def box6980_15_gram35_run0 : Option (Grid 12) := box6980_15_gram35_run0Rows.map Grid.ofRows
private theorem box6980_15_gram35_run0_eq : (box6980_15_gram34_left.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b062536182616531843160315031b586b386b286b18681658673516387537653615365315431)) = box6980_15_gram35_run0 := by decide +kernel

private def box6980_15_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram35_run0.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b062536182616531843160315031b586b386b286b186))).map Grid.toRows)
private def box6980_15_gram35_run8 : Option (Grid 12) := box6980_15_gram35_run8Rows.map Grid.ofRows
private theorem box6980_15_gram35_run8_eq : (box6980_15_gram35_run0.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b062536182616531843160315031b586b386b286b186)) = box6980_15_gram35_run8 := by decide +kernel

private def box6980_15_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram35_run8.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b06253618261))).map Grid.toRows)
private def box6980_15_gram35_run16 : Option (Grid 12) := box6980_15_gram35_run16Rows.map Grid.ofRows
private theorem box6980_15_gram35_run16_eq : (box6980_15_gram35_run8.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b06253618261)) = box6980_15_gram35_run16 := by decide +kernel

private def box6980_15_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram35_run16.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a1747683748371837163))).map Grid.toRows)
private def box6980_15_gram35_run24 : Option (Grid 12) := box6980_15_gram35_run24Rows.map Grid.ofRows
private theorem box6980_15_gram35_run24_eq : (box6980_15_gram35_run16.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a1747683748371837163)) = box6980_15_gram35_run24 := by decide +kernel

private def box6980_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram35_run24.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365))).map Grid.toRows)
private def box6980_15_gram35_run32 : Option (Grid 12) := box6980_15_gram35_run32Rows.map Grid.ofRows
private theorem box6980_15_gram35_run32_eq : (box6980_15_gram35_run24.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365)) = box6980_15_gram35_run32 := by decide +kernel

private def box6980_15_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram35_run32.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651))).map Grid.toRows)
private def box6980_15_gram35_run40 : Option (Grid 12) := box6980_15_gram35_run40Rows.map Grid.ofRows
private theorem box6980_15_gram35_run40_eq : (box6980_15_gram35_run32.bind (run row6980Orientation.signs 8 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651)) = box6980_15_gram35_run40 := by decide +kernel

private def box6980_15_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram35_run40.bind (run row6980Orientation.signs 6 0x21b6b286b865b1a4a1748673))).map Grid.toRows)
private def box6980_15_gram35_run48 : Option (Grid 12) := box6980_15_gram35_run48Rows.map Grid.ofRows
private theorem box6980_15_gram35_run48_eq : (box6980_15_gram35_run40.bind (run row6980Orientation.signs 6 0x21b6b286b865b1a4a1748673)) = box6980_15_gram35_run48 := by decide +kernel

private theorem box6980_15_gram35_run : box6980_15_gram34_left.bind (run row6980Orientation.signs 54 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b062536182616531843160315031b586b386b286b18681658673516387537653615365315431) = box6980_15_gram35_run48 :=
  run_from_eq row6980Orientation.signs 8 46 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b062536182616531843160315031b586b386b286b18681658673516387537653615365315431 box6980_15_gram35_run0_eq (run_from_eq row6980Orientation.signs 8 38 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b062536182616531843160315031b586b386b286b186 box6980_15_gram35_run8_eq (run_from_eq row6980Orientation.signs 8 30 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b06253618261 box6980_15_gram35_run16_eq (run_from_eq row6980Orientation.signs 8 22 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a1747683748371837163 box6980_15_gram35_run24_eq (run_from_eq row6980Orientation.signs 8 14 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365 box6980_15_gram35_run32_eq (run_from_eq row6980Orientation.signs 8 6 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651 box6980_15_gram35_run40_eq (box6980_15_gram35_run48_eq))))))

def box6980_15_gram35 : Tree 12 := .close 54 0x21b6b286b865b1a4a174867371638753b562b5a174a1a57153617651b45165318250b43054105086a176b365b165b0658065a17476837483718371638753865376536153b562b062536182616531843160315031b586b386b286b18681658673516387537653615365315431
theorem box6980_15_gram35_checked : box6980_15_gram35.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram35_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
