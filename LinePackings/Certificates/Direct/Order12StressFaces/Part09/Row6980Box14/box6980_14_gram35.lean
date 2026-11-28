module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

/-! # Gram checks for row 6980 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram34_left.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b06253616531843160315031b586b386b286b1865086816560838673516387537653615365315431))).map Grid.toRows)
private def box6980_14_gram35_run0 : Option (Grid 12) := box6980_14_gram35_run0Rows.map Grid.ofRows
private theorem box6980_14_gram35_run0_eq : (box6980_14_gram34_left.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b06253616531843160315031b586b386b286b1865086816560838673516387537653615365315431)) = box6980_14_gram35_run0 := by decide +kernel

private def box6980_14_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram35_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b06253616531843160315031b586b386b286b18650868165))).map Grid.toRows)
private def box6980_14_gram35_run8 : Option (Grid 12) := box6980_14_gram35_run8Rows.map Grid.ofRows
private theorem box6980_14_gram35_run8_eq : (box6980_14_gram35_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b06253616531843160315031b586b386b286b18650868165)) = box6980_14_gram35_run8 := by decide +kernel

private def box6980_14_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram35_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b062536165318431))).map Grid.toRows)
private def box6980_14_gram35_run16 : Option (Grid 12) := box6980_14_gram35_run16Rows.map Grid.ofRows
private theorem box6980_14_gram35_run16_eq : (box6980_14_gram35_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b062536165318431)) = box6980_14_gram35_run16 := by decide +kernel

private def box6980_14_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram35_run16.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753))).map Grid.toRows)
private def box6980_14_gram35_run24 : Option (Grid 12) := box6980_14_gram35_run24Rows.map Grid.ofRows
private theorem box6980_14_gram35_run24_eq : (box6980_14_gram35_run16.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753)) = box6980_14_gram35_run24 := by decide +kernel

private def box6980_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram35_run24.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165))).map Grid.toRows)
private def box6980_14_gram35_run32 : Option (Grid 12) := box6980_14_gram35_run32Rows.map Grid.ofRows
private theorem box6980_14_gram35_run32_eq : (box6980_14_gram35_run24.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165)) = box6980_14_gram35_run32 := by decide +kernel

private def box6980_14_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram35_run32.bind (run row6980Orientation.signs 4 0x21b6b265b1a4b5a1))).map Grid.toRows)
private def box6980_14_gram35_run40 : Option (Grid 12) := box6980_14_gram35_run40Rows.map Grid.ofRows
private theorem box6980_14_gram35_run40_eq : (box6980_14_gram35_run32.bind (run row6980Orientation.signs 4 0x21b6b265b1a4b5a1)) = box6980_14_gram35_run40 := by decide +kernel

private theorem box6980_14_gram35_run : box6980_14_gram34_left.bind (run row6980Orientation.signs 44 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b06253616531843160315031b586b386b286b1865086816560838673516387537653615365315431) = box6980_14_gram35_run40 :=
  run_from_eq row6980Orientation.signs 8 36 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b06253616531843160315031b586b386b286b1865086816560838673516387537653615365315431 box6980_14_gram35_run0_eq (run_from_eq row6980Orientation.signs 8 28 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b06253616531843160315031b586b386b286b18650868165 box6980_14_gram35_run8_eq (run_from_eq row6980Orientation.signs 8 20 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b062536165318431 box6980_14_gram35_run16_eq (run_from_eq row6980Orientation.signs 8 12 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753 box6980_14_gram35_run24_eq (run_from_eq row6980Orientation.signs 8 4 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165 box6980_14_gram35_run32_eq (box6980_14_gram35_run40_eq)))))

def box6980_14_gram35 : Tree 12 := .close 44 0x21b6b265b1a4b5a1a571b451b43054105086a176b365b165b065a174768365837483718371638753865376536153b562b06253616531843160315031b586b386b286b1865086816560838673516387537653615365315431
theorem box6980_14_gram35_checked : box6980_14_gram35.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram35_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
