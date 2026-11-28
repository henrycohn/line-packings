module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_6_gram165_run : box36647_6_gram164_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram164_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram164_left

private def box36647_6_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram164_left 0 0 5 6 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram165_left : Option (Grid 11) := box36647_6_gram165_leftRows.map Grid.ofRows
private theorem box36647_6_gram165_left_eq : splitChild? row36647Orientation.signs box36647_6_gram164_left 0 0 5 6 (120908491555488) false = box36647_6_gram165_left := by decide +kernel

private def box36647_6_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram164_left 0 0 5 6 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram165_right : Option (Grid 11) := box36647_6_gram165_rightRows.map Grid.ofRows
private theorem box36647_6_gram165_right_eq : splitChild? row36647Orientation.signs box36647_6_gram164_left 0 0 5 6 (120908491555488) true = box36647_6_gram165_right := by decide +kernel

private def box36647_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram165_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_6_gram166_run0 : Option (Grid 11) := box36647_6_gram166_run0Rows.map Grid.ofRows
private theorem box36647_6_gram166_run0_eq : (box36647_6_gram165_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_6_gram166_run0 := by decide +kernel

private theorem box36647_6_gram166_run : box36647_6_gram165_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_6_gram166_run0 :=
  box36647_6_gram166_run0_eq

private def box36647_6_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram166_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram166_left : Option (Grid 11) := box36647_6_gram166_leftRows.map Grid.ofRows
private theorem box36647_6_gram166_left_eq : splitChild? row36647Orientation.signs box36647_6_gram166_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram166_left := by decide +kernel

private def box36647_6_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram166_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram166_right : Option (Grid 11) := box36647_6_gram166_rightRows.map Grid.ofRows
private theorem box36647_6_gram166_right_eq : splitChild? row36647Orientation.signs box36647_6_gram166_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram166_right := by decide +kernel

private def box36647_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram166_left.bind (run row36647Orientation.signs 3 0x42a6a4969564))).map Grid.toRows)
private def box36647_6_gram167_run0 : Option (Grid 11) := box36647_6_gram167_run0Rows.map Grid.ofRows
private theorem box36647_6_gram167_run0_eq : (box36647_6_gram166_left.bind (run row36647Orientation.signs 3 0x42a6a4969564)) = box36647_6_gram167_run0 := by decide +kernel

private theorem box36647_6_gram167_run : box36647_6_gram166_left.bind (run row36647Orientation.signs 3 0x42a6a4969564) = box36647_6_gram167_run0 :=
  box36647_6_gram167_run0_eq

private def box36647_6_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram167_run0 0 0 4 5 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram167_left : Option (Grid 11) := box36647_6_gram167_leftRows.map Grid.ofRows
private theorem box36647_6_gram167_left_eq : splitChild? row36647Orientation.signs box36647_6_gram167_run0 0 0 4 5 (57309910024795) false = box36647_6_gram167_left := by decide +kernel

private def box36647_6_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram167_run0 0 0 4 5 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram167_right : Option (Grid 11) := box36647_6_gram167_rightRows.map Grid.ofRows
private theorem box36647_6_gram167_right_eq : splitChild? row36647Orientation.signs box36647_6_gram167_run0 0 0 4 5 (57309910024795) true = box36647_6_gram167_right := by decide +kernel

private def box36647_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram167_left.bind (run row36647Orientation.signs 8 0x321042a6a4652154a452645242a6a45264523120321042a6a465a45264524251a0515021312042a62154a452425121a6a465426561949154))).map Grid.toRows)
private def box36647_6_gram168_run0 : Option (Grid 11) := box36647_6_gram168_run0Rows.map Grid.ofRows
private theorem box36647_6_gram168_run0_eq : (box36647_6_gram167_left.bind (run row36647Orientation.signs 8 0x321042a6a4652154a452645242a6a45264523120321042a6a465a45264524251a0515021312042a62154a452425121a6a465426561949154)) = box36647_6_gram168_run0 := by decide +kernel

private def box36647_6_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram168_run0.bind (run row36647Orientation.signs 8 0x321042a6a4652154a452645242a6a45264523120321042a6a465a45264524251a0515021312042a6))).map Grid.toRows)
private def box36647_6_gram168_run8 : Option (Grid 11) := box36647_6_gram168_run8Rows.map Grid.ofRows
private theorem box36647_6_gram168_run8_eq : (box36647_6_gram168_run0.bind (run row36647Orientation.signs 8 0x321042a6a4652154a452645242a6a45264523120321042a6a465a45264524251a0515021312042a6)) = box36647_6_gram168_run8 := by decide +kernel

private def box36647_6_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram168_run8.bind (run row36647Orientation.signs 8 0x321042a6a4652154a452645242a6a45264523120321042a6))).map Grid.toRows)
private def box36647_6_gram168_run16 : Option (Grid 11) := box36647_6_gram168_run16Rows.map Grid.ofRows
private theorem box36647_6_gram168_run16_eq : (box36647_6_gram168_run8.bind (run row36647Orientation.signs 8 0x321042a6a4652154a452645242a6a45264523120321042a6)) = box36647_6_gram168_run16 := by decide +kernel

private def box36647_6_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram168_run16.bind (run row36647Orientation.signs 4 0x321042a6a4652154))).map Grid.toRows)
private def box36647_6_gram168_run24 : Option (Grid 11) := box36647_6_gram168_run24Rows.map Grid.ofRows
private theorem box36647_6_gram168_run24_eq : (box36647_6_gram168_run16.bind (run row36647Orientation.signs 4 0x321042a6a4652154)) = box36647_6_gram168_run24 := by decide +kernel

private theorem box36647_6_gram168_run : box36647_6_gram167_left.bind (run row36647Orientation.signs 28 0x321042a6a4652154a452645242a6a45264523120321042a6a465a45264524251a0515021312042a62154a452425121a6a465426561949154) = box36647_6_gram168_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x321042a6a4652154a452645242a6a45264523120321042a6a465a45264524251a0515021312042a62154a452425121a6a465426561949154 box36647_6_gram168_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x321042a6a4652154a452645242a6a45264523120321042a6a465a45264524251a0515021312042a6 box36647_6_gram168_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x321042a6a4652154a452645242a6a45264523120321042a6 box36647_6_gram168_run16_eq (box36647_6_gram168_run24_eq)))

private def box36647_6_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram168_run24 0 0 5 6 (108188775249349) false).map Grid.toRows)
private def box36647_6_gram168_left : Option (Grid 11) := box36647_6_gram168_leftRows.map Grid.ofRows
private theorem box36647_6_gram168_left_eq : splitChild? row36647Orientation.signs box36647_6_gram168_run24 0 0 5 6 (108188775249349) false = box36647_6_gram168_left := by decide +kernel

private def box36647_6_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram168_run24 0 0 5 6 (108188775249349) true).map Grid.toRows)
private def box36647_6_gram168_right : Option (Grid 11) := box36647_6_gram168_rightRows.map Grid.ofRows
private theorem box36647_6_gram168_right_eq : splitChild? row36647Orientation.signs box36647_6_gram168_run24 0 0 5 6 (108188775249349) true = box36647_6_gram168_right := by decide +kernel

private def box36647_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram168_left.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a4526452605240518041502142a681a621a6a465a265a165869495646154a4526452615240515021))).map Grid.toRows)
private def box36647_6_gram169_run0 : Option (Grid 11) := box36647_6_gram169_run0Rows.map Grid.ofRows
private theorem box36647_6_gram169_run0_eq : (box36647_6_gram168_left.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a4526452605240518041502142a681a621a6a465a265a165869495646154a4526452615240515021)) = box36647_6_gram169_run0 := by decide +kernel

private def box36647_6_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram169_run0.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a4526452605240518041502142a681a621a6a465a265a165))).map Grid.toRows)
private def box36647_6_gram169_run8 : Option (Grid 11) := box36647_6_gram169_run8Rows.map Grid.ofRows
private theorem box36647_6_gram169_run8_eq : (box36647_6_gram169_run0.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a4526452605240518041502142a681a621a6a465a265a165)) = box36647_6_gram169_run8 := by decide +kernel

private def box36647_6_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram169_run8.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a452645260524051))).map Grid.toRows)
private def box36647_6_gram169_run16 : Option (Grid 11) := box36647_6_gram169_run16Rows.map Grid.ofRows
private theorem box36647_6_gram169_run16_eq : (box36647_6_gram169_run8.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a452645260524051)) = box36647_6_gram169_run16 := by decide +kernel

private def box36647_6_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram169_run16.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a48694))).map Grid.toRows)
private def box36647_6_gram169_run24 : Option (Grid 11) := box36647_6_gram169_run24Rows.map Grid.ofRows
private theorem box36647_6_gram169_run24_eq : (box36647_6_gram169_run16.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a48694)) = box36647_6_gram169_run24 := by decide +kernel

private def box36647_6_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram169_run24.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a6))).map Grid.toRows)
private def box36647_6_gram169_run32 : Option (Grid 11) := box36647_6_gram169_run32Rows.map Grid.ofRows
private theorem box36647_6_gram169_run32_eq : (box36647_6_gram169_run24.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a6)) = box36647_6_gram169_run32 := by decide +kernel

private def box36647_6_gram169_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram169_run32.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961))).map Grid.toRows)
private def box36647_6_gram169_run40 : Option (Grid 11) := box36647_6_gram169_run40Rows.map Grid.ofRows
private theorem box36647_6_gram169_run40_eq : (box36647_6_gram169_run32.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961)) = box36647_6_gram169_run40 := by decide +kernel

private def box36647_6_gram169_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram169_run40.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154))).map Grid.toRows)
private def box36647_6_gram169_run48 : Option (Grid 11) := box36647_6_gram169_run48Rows.map Grid.ofRows
private theorem box36647_6_gram169_run48_eq : (box36647_6_gram169_run40.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154)) = box36647_6_gram169_run48 := by decide +kernel

private def box36647_6_gram169_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram169_run48.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a48694))).map Grid.toRows)
private def box36647_6_gram169_run56 : Option (Grid 11) := box36647_6_gram169_run56Rows.map Grid.ofRows
private theorem box36647_6_gram169_run56_eq : (box36647_6_gram169_run48.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a48694)) = box36647_6_gram169_run56 := by decide +kernel

private def box36647_6_gram169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram169_run56.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a85397))).map Grid.toRows)
private def box36647_6_gram169_run64 : Option (Grid 11) := box36647_6_gram169_run64Rows.map Grid.ofRows
private theorem box36647_6_gram169_run64_eq : (box36647_6_gram169_run56.bind (run row36647Orientation.signs 8 0x807380537092907280728742854253427451502192707120821090a85397)) = box36647_6_gram169_run64 := by decide +kernel

private def box36647_6_gram169_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram169_run64.bind (run row36647Orientation.signs 7 0x8073805370929072807287428542))).map Grid.toRows)
private def box36647_6_gram169_run72 : Option (Grid 11) := box36647_6_gram169_run72Rows.map Grid.ofRows
private theorem box36647_6_gram169_run72_eq : (box36647_6_gram169_run64.bind (run row36647Orientation.signs 7 0x8073805370929072807287428542)) = box36647_6_gram169_run72 := by decide +kernel

private theorem box36647_6_gram169_run : box36647_6_gram168_left.bind (run row36647Orientation.signs 79 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a4526452605240518041502142a681a621a6a465a265a165869495646154a4526452615240515021) = box36647_6_gram169_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a4526452605240518041502142a681a621a6a465a265a165869495646154a4526452615240515021 box36647_6_gram169_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a4526452605240518041502142a681a621a6a465a265a165 box36647_6_gram169_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a452645260524051 box36647_6_gram169_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a48694 box36647_6_gram169_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a6 box36647_6_gram169_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961 box36647_6_gram169_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154 box36647_6_gram169_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a48694 box36647_6_gram169_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x807380537092907280728742854253427451502192707120821090a85397 box36647_6_gram169_run64_eq (box36647_6_gram169_run72_eq)))))))))

def box36647_6_gram169 : Tree 11 := .close 79 0x807380537092907280728742854253427451502192707120821090a8539785a642a681a674959085a16586a4869493849864956486549254725471546154215470834382a4526452874290a1a961a06190418041a021821043a885a682a642a681a621a67495a465a16586a486949184956491546154a4526452605240518041502142a681a621a6a465a265a165869495646154a4526452615240515021
private theorem box36647_6_gram169_checked : box36647_6_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram168_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram169_run (by decide +kernel)

private def box36647_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram168_right.bind (run row36647Orientation.signs 8 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a46586a48694a4526452804181a6a465a2654265a165869461546452615240515021))).map Grid.toRows)
private def box36647_6_gram170_run0 : Option (Grid 11) := box36647_6_gram170_run0Rows.map Grid.ofRows
private theorem box36647_6_gram170_run0_eq : (box36647_6_gram168_right.bind (run row36647Orientation.signs 8 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a46586a48694a4526452804181a6a465a2654265a165869461546452615240515021)) = box36647_6_gram170_run0 := by decide +kernel

private def box36647_6_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram170_run0.bind (run row36647Orientation.signs 8 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a46586a48694a4526452804181a6a465a265))).map Grid.toRows)
private def box36647_6_gram170_run8 : Option (Grid 11) := box36647_6_gram170_run8Rows.map Grid.ofRows
private theorem box36647_6_gram170_run8_eq : (box36647_6_gram170_run0.bind (run row36647Orientation.signs 8 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a46586a48694a4526452804181a6a465a265)) = box36647_6_gram170_run8 := by decide +kernel

private def box36647_6_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram170_run8.bind (run row36647Orientation.signs 8 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a465))).map Grid.toRows)
private def box36647_6_gram170_run16 : Option (Grid 11) := box36647_6_gram170_run16Rows.map Grid.ofRows
private theorem box36647_6_gram170_run16_eq : (box36647_6_gram170_run8.bind (run row36647Orientation.signs 8 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a465)) = box36647_6_gram170_run16 := by decide +kernel

private def box36647_6_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram170_run16.bind (run row36647Orientation.signs 7 0xa120a083a342a02142a621544382))).map Grid.toRows)
private def box36647_6_gram170_run24 : Option (Grid 11) := box36647_6_gram170_run24Rows.map Grid.ofRows
private theorem box36647_6_gram170_run24_eq : (box36647_6_gram170_run16.bind (run row36647Orientation.signs 7 0xa120a083a342a02142a621544382)) = box36647_6_gram170_run24 := by decide +kernel

private theorem box36647_6_gram170_run : box36647_6_gram168_right.bind (run row36647Orientation.signs 31 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a46586a48694a4526452804181a6a465a2654265a165869461546452615240515021) = box36647_6_gram170_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a46586a48694a4526452804181a6a465a2654265a165869461546452615240515021 box36647_6_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a46586a48694a4526452804181a6a465a265 box36647_6_gram170_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a465 box36647_6_gram170_run16_eq (box36647_6_gram170_run24_eq)))

def box36647_6_gram170 : Tree 11 := .close 31 0xa120a083a342a02142a621544382a4526452821043a882a642a681a6a46586a48694a4526452804181a6a465a2654265a165869461546452615240515021
private theorem box36647_6_gram170_checked : box36647_6_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram168_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram170_run (by decide +kernel)

def box36647_6_gram168 : Tree 11 := .split 28 0x321042a6a4652154a452645242a6a45264523120321042a6a465a45264524251a0515021312042a62154a452425121a6a465426561949154 5 6 (108188775249349) box36647_6_gram169 box36647_6_gram170
private theorem box36647_6_gram168_checked : box36647_6_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram167_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram168_run box36647_6_gram168_left_eq box36647_6_gram168_right_eq box36647_6_gram169_checked box36647_6_gram170_checked

private def box36647_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram167_right.bind (run row36647Orientation.signs 8 0x502186942154a45242a6a452a0524251502142a62154a452425121a6a465426561949154))).map Grid.toRows)
private def box36647_6_gram171_run0 : Option (Grid 11) := box36647_6_gram171_run0Rows.map Grid.ofRows
private theorem box36647_6_gram171_run0_eq : (box36647_6_gram167_right.bind (run row36647Orientation.signs 8 0x502186942154a45242a6a452a0524251502142a62154a452425121a6a465426561949154)) = box36647_6_gram171_run0 := by decide +kernel

private def box36647_6_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram171_run0.bind (run row36647Orientation.signs 8 0x502186942154a45242a6a452a0524251502142a6))).map Grid.toRows)
private def box36647_6_gram171_run8 : Option (Grid 11) := box36647_6_gram171_run8Rows.map Grid.ofRows
private theorem box36647_6_gram171_run8_eq : (box36647_6_gram171_run0.bind (run row36647Orientation.signs 8 0x502186942154a45242a6a452a0524251502142a6)) = box36647_6_gram171_run8 := by decide +kernel

private def box36647_6_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram171_run8.bind (run row36647Orientation.signs 2 0x50218694))).map Grid.toRows)
private def box36647_6_gram171_run16 : Option (Grid 11) := box36647_6_gram171_run16Rows.map Grid.ofRows
private theorem box36647_6_gram171_run16_eq : (box36647_6_gram171_run8.bind (run row36647Orientation.signs 2 0x50218694)) = box36647_6_gram171_run16 := by decide +kernel

private theorem box36647_6_gram171_run : box36647_6_gram167_right.bind (run row36647Orientation.signs 18 0x502186942154a45242a6a452a0524251502142a62154a452425121a6a465426561949154) = box36647_6_gram171_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x502186942154a45242a6a452a0524251502142a62154a452425121a6a465426561949154 box36647_6_gram171_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x502186942154a45242a6a452a0524251502142a6 box36647_6_gram171_run8_eq (box36647_6_gram171_run16_eq))

private def box36647_6_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram171_run16 0 0 5 6 (108188775249349) false).map Grid.toRows)
private def box36647_6_gram171_left : Option (Grid 11) := box36647_6_gram171_leftRows.map Grid.ofRows
private theorem box36647_6_gram171_left_eq : splitChild? row36647Orientation.signs box36647_6_gram171_run16 0 0 5 6 (108188775249349) false = box36647_6_gram171_left := by decide +kernel

private def box36647_6_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram171_run16 0 0 5 6 (108188775249349) true).map Grid.toRows)
private def box36647_6_gram171_right : Option (Grid 11) := box36647_6_gram171_rightRows.map Grid.ofRows
private theorem box36647_6_gram171_right_eq : splitChild? row36647Orientation.signs box36647_6_gram171_run16 0 0 5 6 (108188775249349) true = box36647_6_gram171_right := by decide +kernel

private def box36647_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram171_left.bind (run row36647Orientation.signs 8 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a45264526052506140518541502142a681a621a6a465a265a16586946154645261526052))).map Grid.toRows)
private def box36647_6_gram172_run0 : Option (Grid 11) := box36647_6_gram172_run0Rows.map Grid.ofRows
private theorem box36647_6_gram172_run0_eq : (box36647_6_gram171_left.bind (run row36647Orientation.signs 8 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a45264526052506140518541502142a681a621a6a465a265a16586946154645261526052)) = box36647_6_gram172_run0 := by decide +kernel

private def box36647_6_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram172_run0.bind (run row36647Orientation.signs 8 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a45264526052506140518541502142a681a621a6))).map Grid.toRows)
private def box36647_6_gram172_run8 : Option (Grid 11) := box36647_6_gram172_run8Rows.map Grid.ofRows
private theorem box36647_6_gram172_run8_eq : (box36647_6_gram172_run0.bind (run row36647Orientation.signs 8 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a45264526052506140518541502142a681a621a6)) = box36647_6_gram172_run8 := by decide +kernel

private def box36647_6_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram172_run8.bind (run row36647Orientation.signs 8 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a4526452))).map Grid.toRows)
private def box36647_6_gram172_run16 : Option (Grid 11) := box36647_6_gram172_run16Rows.map Grid.ofRows
private theorem box36647_6_gram172_run16_eq : (box36647_6_gram172_run8.bind (run row36647Orientation.signs 8 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a4526452)) = box36647_6_gram172_run16 := by decide +kernel

private def box36647_6_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram172_run16.bind (run row36647Orientation.signs 8 0x40a840757083a452874240518041a0215021821082a642a681a67495a165))).map Grid.toRows)
private def box36647_6_gram172_run24 : Option (Grid 11) := box36647_6_gram172_run24Rows.map Grid.ofRows
private theorem box36647_6_gram172_run24_eq : (box36647_6_gram172_run16.bind (run row36647Orientation.signs 8 0x40a840757083a452874240518041a0215021821082a642a681a67495a165)) = box36647_6_gram172_run24 := by decide +kernel

private def box36647_6_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram172_run24.bind (run row36647Orientation.signs 7 0x40a840757083a452874240518041))).map Grid.toRows)
private def box36647_6_gram172_run32 : Option (Grid 11) := box36647_6_gram172_run32Rows.map Grid.ofRows
private theorem box36647_6_gram172_run32_eq : (box36647_6_gram172_run24.bind (run row36647Orientation.signs 7 0x40a840757083a452874240518041)) = box36647_6_gram172_run32 := by decide +kernel

private theorem box36647_6_gram172_run : box36647_6_gram171_left.bind (run row36647Orientation.signs 39 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a45264526052506140518541502142a681a621a6a465a265a16586946154645261526052) = box36647_6_gram172_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a45264526052506140518541502142a681a621a6a465a265a16586946154645261526052 box36647_6_gram172_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a45264526052506140518541502142a681a621a6 box36647_6_gram172_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a4526452 box36647_6_gram172_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x40a840757083a452874240518041a0215021821082a642a681a67495a165 box36647_6_gram172_run24_eq (box36647_6_gram172_run32_eq))))

def box36647_6_gram172 : Tree 11 := .close 39 0x40a840757083a452874240518041a0215021821082a642a681a67495a165806586a48694956461542154a45264526052506140518541502142a681a621a6a465a265a16586946154645261526052
private theorem box36647_6_gram172_checked : box36647_6_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram171_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram172_run (by decide +kernel)

private def box36647_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram171_right.bind (run row36647Orientation.signs 8 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a16586a486949564915461542154a4526452605242a6a465a2659864956464526152))).map Grid.toRows)
private def box36647_6_gram173_run0 : Option (Grid 11) := box36647_6_gram173_run0Rows.map Grid.ofRows
private theorem box36647_6_gram173_run0_eq : (box36647_6_gram171_right.bind (run row36647Orientation.signs 8 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a16586a486949564915461542154a4526452605242a6a465a2659864956464526152)) = box36647_6_gram173_run0 := by decide +kernel

private def box36647_6_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram173_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a16586a486949564915461542154a4526452))).map Grid.toRows)
private def box36647_6_gram173_run8 : Option (Grid 11) := box36647_6_gram173_run8Rows.map Grid.ofRows
private theorem box36647_6_gram173_run8_eq : (box36647_6_gram173_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a16586a486949564915461542154a4526452)) = box36647_6_gram173_run8 := by decide +kernel

private def box36647_6_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram173_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a165))).map Grid.toRows)
private def box36647_6_gram173_run16 : Option (Grid 11) := box36647_6_gram173_run16Rows.map Grid.ofRows
private theorem box36647_6_gram173_run16_eq : (box36647_6_gram173_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a165)) = box36647_6_gram173_run16 := by decide +kernel

private def box36647_6_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram173_run16.bind (run row36647Orientation.signs 8 0x5042504140a8a465a084a452645240518041a021502181a9985491542154))).map Grid.toRows)
private def box36647_6_gram173_run24 : Option (Grid 11) := box36647_6_gram173_run24Rows.map Grid.ofRows
private theorem box36647_6_gram173_run24_eq : (box36647_6_gram173_run16.bind (run row36647Orientation.signs 8 0x5042504140a8a465a084a452645240518041a021502181a9985491542154)) = box36647_6_gram173_run24 := by decide +kernel

private def box36647_6_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram173_run24.bind (run row36647Orientation.signs 7 0x5042504140a8a465a084a4526452))).map Grid.toRows)
private def box36647_6_gram173_run32 : Option (Grid 11) := box36647_6_gram173_run32Rows.map Grid.ofRows
private theorem box36647_6_gram173_run32_eq : (box36647_6_gram173_run24.bind (run row36647Orientation.signs 7 0x5042504140a8a465a084a4526452)) = box36647_6_gram173_run32 := by decide +kernel

private theorem box36647_6_gram173_run : box36647_6_gram171_right.bind (run row36647Orientation.signs 39 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a16586a486949564915461542154a4526452605242a6a465a2659864956464526152) = box36647_6_gram173_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a16586a486949564915461542154a4526452605242a6a465a2659864956464526152 box36647_6_gram173_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a16586a486949564915461542154a4526452 box36647_6_gram173_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a165 box36647_6_gram173_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x5042504140a8a465a084a452645240518041a021502181a9985491542154 box36647_6_gram173_run24_eq (box36647_6_gram173_run32_eq))))

def box36647_6_gram173 : Tree 11 := .close 39 0x5042504140a8a465a084a452645240518041a021502181a9985491542154a96150614051502185a642a6a465a16586a486949564915461542154a4526452605242a6a465a2659864956464526152
private theorem box36647_6_gram173_checked : box36647_6_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram171_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram173_run (by decide +kernel)

def box36647_6_gram171 : Tree 11 := .split 18 0x502186942154a45242a6a452a0524251502142a62154a452425121a6a465426561949154 5 6 (108188775249349) box36647_6_gram172 box36647_6_gram173
private theorem box36647_6_gram171_checked : box36647_6_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram167_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram171_run box36647_6_gram171_left_eq box36647_6_gram171_right_eq box36647_6_gram172_checked box36647_6_gram173_checked

def box36647_6_gram167 : Tree 11 := .split 3 0x42a6a4969564 4 5 (57309910024795) box36647_6_gram168 box36647_6_gram171
private theorem box36647_6_gram167_checked : box36647_6_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram166_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram167_run box36647_6_gram167_left_eq box36647_6_gram167_right_eq box36647_6_gram168_checked box36647_6_gram171_checked

private def box36647_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram166_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_6_gram174_run0 : Option (Grid 11) := box36647_6_gram174_run0Rows.map Grid.ofRows
private theorem box36647_6_gram174_run0_eq : (box36647_6_gram166_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564)) = box36647_6_gram174_run0 := by decide +kernel

private theorem box36647_6_gram174_run : box36647_6_gram166_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564) = box36647_6_gram174_run0 :=
  box36647_6_gram174_run0_eq

def box36647_6_gram174 : Tree 11 := .close 8 0x6542425121a642656194915442a69564
private theorem box36647_6_gram174_checked : box36647_6_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram166_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram174_run (by decide +kernel)

def box36647_6_gram166 : Tree 11 := .split 1 0xa265 4 6 (-171787356780043) box36647_6_gram167 box36647_6_gram174
private theorem box36647_6_gram166_checked : box36647_6_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram165_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram166_run box36647_6_gram166_left_eq box36647_6_gram166_right_eq box36647_6_gram167_checked box36647_6_gram174_checked

private def box36647_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram165_right.bind (run row36647Orientation.signs 5 0x6152927621a5a2657652))).map Grid.toRows)
private def box36647_6_gram175_run0 : Option (Grid 11) := box36647_6_gram175_run0Rows.map Grid.ofRows
private theorem box36647_6_gram175_run0_eq : (box36647_6_gram165_right.bind (run row36647Orientation.signs 5 0x6152927621a5a2657652)) = box36647_6_gram175_run0 := by decide +kernel

private theorem box36647_6_gram175_run : box36647_6_gram165_right.bind (run row36647Orientation.signs 5 0x6152927621a5a2657652) = box36647_6_gram175_run0 :=
  box36647_6_gram175_run0_eq

private def box36647_6_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram175_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram175_left : Option (Grid 11) := box36647_6_gram175_leftRows.map Grid.ofRows
private theorem box36647_6_gram175_left_eq : splitChild? row36647Orientation.signs box36647_6_gram175_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram175_left := by decide +kernel

private def box36647_6_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram175_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram175_right : Option (Grid 11) := box36647_6_gram175_rightRows.map Grid.ofRows
private theorem box36647_6_gram175_right_eq : splitChild? row36647Orientation.signs box36647_6_gram175_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram175_right := by decide +kernel

private def box36647_6_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram175_left.bind (run row36647Orientation.signs 5 0xa964986442a6a4968694))).map Grid.toRows)
private def box36647_6_gram176_run0 : Option (Grid 11) := box36647_6_gram176_run0Rows.map Grid.ofRows
private theorem box36647_6_gram176_run0_eq : (box36647_6_gram175_left.bind (run row36647Orientation.signs 5 0xa964986442a6a4968694)) = box36647_6_gram176_run0 := by decide +kernel

private theorem box36647_6_gram176_run : box36647_6_gram175_left.bind (run row36647Orientation.signs 5 0xa964986442a6a4968694) = box36647_6_gram176_run0 :=
  box36647_6_gram176_run0_eq

private def box36647_6_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram176_run0 0 0 4 5 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram176_left : Option (Grid 11) := box36647_6_gram176_leftRows.map Grid.ofRows
private theorem box36647_6_gram176_left_eq : splitChild? row36647Orientation.signs box36647_6_gram176_run0 0 0 4 5 (57309910024795) false = box36647_6_gram176_left := by decide +kernel

private def box36647_6_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram176_run0 0 0 4 5 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram176_right : Option (Grid 11) := box36647_6_gram176_rightRows.map Grid.ofRows
private theorem box36647_6_gram176_right_eq : splitChild? row36647Orientation.signs box36647_6_gram176_run0 0 0 4 5 (57309910024795) true = box36647_6_gram176_right := by decide +kernel

private def box36647_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram176_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_6_gram177_run0 : Option (Grid 11) := box36647_6_gram177_run0Rows.map Grid.ofRows
private theorem box36647_6_gram177_run0_eq : (box36647_6_gram176_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_6_gram177_run0 := by decide +kernel

private theorem box36647_6_gram177_run : box36647_6_gram176_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_6_gram177_run0 :=
  box36647_6_gram177_run0_eq

private def box36647_6_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram177_run0 0 0 5 6 (133628207861626) false).map Grid.toRows)
private def box36647_6_gram177_left : Option (Grid 11) := box36647_6_gram177_leftRows.map Grid.ofRows
private theorem box36647_6_gram177_left_eq : splitChild? row36647Orientation.signs box36647_6_gram177_run0 0 0 5 6 (133628207861626) false = box36647_6_gram177_left := by decide +kernel

private def box36647_6_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram177_run0 0 0 5 6 (133628207861626) true).map Grid.toRows)
private def box36647_6_gram177_right : Option (Grid 11) := box36647_6_gram177_rightRows.map Grid.ofRows
private theorem box36647_6_gram177_right_eq : splitChild? row36647Orientation.signs box36647_6_gram177_run0 0 0 5 6 (133628207861626) true = box36647_6_gram177_right := by decide +kernel

private def box36647_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram177_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a48694956491546154a45264526152425195642154a06264526052425182a621a6a465a2654265))).map Grid.toRows)
private def box36647_6_gram178_run0 : Option (Grid 11) := box36647_6_gram178_run0Rows.map Grid.ofRows
private theorem box36647_6_gram178_run0_eq : (box36647_6_gram177_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a48694956491546154a45264526152425195642154a06264526052425182a621a6a465a2654265)) = box36647_6_gram178_run0 := by decide +kernel

private def box36647_6_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram178_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a48694956491546154a45264526152425195642154a062))).map Grid.toRows)
private def box36647_6_gram178_run8 : Option (Grid 11) := box36647_6_gram178_run8Rows.map Grid.ofRows
private theorem box36647_6_gram178_run8_eq : (box36647_6_gram178_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a48694956491546154a45264526152425195642154a062)) = box36647_6_gram178_run8 := by decide +kernel

private def box36647_6_gram178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram178_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a4869495649154))).map Grid.toRows)
private def box36647_6_gram178_run16 : Option (Grid 11) := box36647_6_gram178_run16Rows.map Grid.ofRows
private theorem box36647_6_gram178_run16_eq : (box36647_6_gram178_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a4869495649154)) = box36647_6_gram178_run16 := by decide +kernel

private def box36647_6_gram178_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram178_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a9617651405150213120))).map Grid.toRows)
private def box36647_6_gram178_run24 : Option (Grid 11) := box36647_6_gram178_run24Rows.map Grid.ofRows
private theorem box36647_6_gram178_run24_eq : (box36647_6_gram178_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a9617651405150213120)) = box36647_6_gram178_run24 := by decide +kernel

private def box36647_6_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram178_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a9))).map Grid.toRows)
private def box36647_6_gram178_run32 : Option (Grid 11) := box36647_6_gram178_run32Rows.map Grid.ofRows
private theorem box36647_6_gram178_run32_eq : (box36647_6_gram178_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a9)) = box36647_6_gram178_run32 := by decide +kernel

private def box36647_6_gram178_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram178_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6))).map Grid.toRows)
private def box36647_6_gram178_run40 : Option (Grid 11) := box36647_6_gram178_run40Rows.map Grid.ofRows
private theorem box36647_6_gram178_run40_eq : (box36647_6_gram178_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6)) = box36647_6_gram178_run40 := by decide +kernel

private def box36647_6_gram178_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram178_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a3929382))).map Grid.toRows)
private def box36647_6_gram178_run48 : Option (Grid 11) := box36647_6_gram178_run48Rows.map Grid.ofRows
private theorem box36647_6_gram178_run48_eq : (box36647_6_gram178_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061321043a8a3929382)) = box36647_6_gram178_run48 := by decide +kernel

private def box36647_6_gram178_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram178_run48.bind (run row36647Orientation.signs 2 0x21a0a120))).map Grid.toRows)
private def box36647_6_gram178_run56 : Option (Grid 11) := box36647_6_gram178_run56Rows.map Grid.ofRows
private theorem box36647_6_gram178_run56_eq : (box36647_6_gram178_run48.bind (run row36647Orientation.signs 2 0x21a0a120)) = box36647_6_gram178_run56 := by decide +kernel

private theorem box36647_6_gram178_run : box36647_6_gram177_left.bind (run row36647Orientation.signs 58 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a48694956491546154a45264526152425195642154a06264526052425182a621a6a465a2654265) = box36647_6_gram178_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a48694956491546154a45264526152425195642154a06264526052425182a621a6a465a2654265 box36647_6_gram178_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a48694956491546154a45264526152425195642154a062 box36647_6_gram178_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a4869495649154 box36647_6_gram178_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a9617651405150213120 box36647_6_gram178_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a9 box36647_6_gram178_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6 box36647_6_gram178_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x21a0a120a210a083a342a061321043a8a3929382 box36647_6_gram178_run48_eq (box36647_6_gram178_run56_eq)))))))

def box36647_6_gram178 : Tree 11 := .close 58 0x21a0a120a210a083a342a061321043a8a39293826052506131208210321082a981a992a6927698546052a96180413120321085a981a998549154a961765140515021312085a6a465a165216586a48694956491546154a45264526152425195642154a06264526052425182a621a6a465a2654265
private theorem box36647_6_gram178_checked : box36647_6_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram177_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram178_run (by decide +kernel)

private def box36647_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram177_right.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a942656194a9649154a4526152425185a682a642a621a69276a465a26595647652))).map Grid.toRows)
private def box36647_6_gram179_run0 : Option (Grid 11) := box36647_6_gram179_run0Rows.map Grid.ofRows
private theorem box36647_6_gram179_run0_eq : (box36647_6_gram177_right.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a942656194a9649154a4526152425185a682a642a621a69276a465a26595647652)) = box36647_6_gram179_run0 := by decide +kernel

private def box36647_6_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run0.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a942656194a9649154a4526152425185a6))).map Grid.toRows)
private def box36647_6_gram179_run8 : Option (Grid 11) := box36647_6_gram179_run8Rows.map Grid.ofRows
private theorem box36647_6_gram179_run8_eq : (box36647_6_gram179_run0.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a942656194a9649154a4526152425185a6)) = box36647_6_gram179_run8 := by decide +kernel

private def box36647_6_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run8.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a9))).map Grid.toRows)
private def box36647_6_gram179_run16 : Option (Grid 11) := box36647_6_gram179_run16Rows.map Grid.ofRows
private theorem box36647_6_gram179_run16_eq : (box36647_6_gram179_run8.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a9)) = box36647_6_gram179_run16 := by decide +kernel

private def box36647_6_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run16.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562))).map Grid.toRows)
private def box36647_6_gram179_run24 : Option (Grid 11) := box36647_6_gram179_run24Rows.map Grid.ofRows
private theorem box36647_6_gram179_run24_eq : (box36647_6_gram179_run16.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562)) = box36647_6_gram179_run24 := by decide +kernel

private def box36647_6_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run24.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152))).map Grid.toRows)
private def box36647_6_gram179_run32 : Option (Grid 11) := box36647_6_gram179_run32Rows.map Grid.ofRows
private theorem box36647_6_gram179_run32_eq : (box36647_6_gram179_run24.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152)) = box36647_6_gram179_run32 := by decide +kernel

private def box36647_6_gram179_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run32.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021))).map Grid.toRows)
private def box36647_6_gram179_run40 : Option (Grid 11) := box36647_6_gram179_run40Rows.map Grid.ofRows
private theorem box36647_6_gram179_run40_eq : (box36647_6_gram179_run32.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021)) = box36647_6_gram179_run40 := by decide +kernel

private def box36647_6_gram179_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run40.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a998549154))).map Grid.toRows)
private def box36647_6_gram179_run48 : Option (Grid 11) := box36647_6_gram179_run48Rows.map Grid.ofRows
private theorem box36647_6_gram179_run48_eq : (box36647_6_gram179_run40.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a998549154)) = box36647_6_gram179_run48 := by decide +kernel

private def box36647_6_gram179_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run48.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1))).map Grid.toRows)
private def box36647_6_gram179_run56 : Option (Grid 11) := box36647_6_gram179_run56Rows.map Grid.ofRows
private theorem box36647_6_gram179_run56_eq : (box36647_6_gram179_run48.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1)) = box36647_6_gram179_run56 := by decide +kernel

private def box36647_6_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run56.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a961312082103210))).map Grid.toRows)
private def box36647_6_gram179_run64 : Option (Grid 11) := box36647_6_gram179_run64Rows.map Grid.ofRows
private theorem box36647_6_gram179_run64_eq : (box36647_6_gram179_run56.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a961312082103210)) = box36647_6_gram179_run64 := by decide +kernel

private def box36647_6_gram179_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run64.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154))).map Grid.toRows)
private def box36647_6_gram179_run72 : Option (Grid 11) := box36647_6_gram179_run72Rows.map Grid.ofRows
private theorem box36647_6_gram179_run72_eq : (box36647_6_gram179_run64.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321043a842962154)) = box36647_6_gram179_run72 := by decide +kernel

private def box36647_6_gram179_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram179_run72.bind (run row36647Orientation.signs 5 0xa120a210a1652154a083))).map Grid.toRows)
private def box36647_6_gram179_run80 : Option (Grid 11) := box36647_6_gram179_run80Rows.map Grid.ofRows
private theorem box36647_6_gram179_run80_eq : (box36647_6_gram179_run72.bind (run row36647Orientation.signs 5 0xa120a210a1652154a083)) = box36647_6_gram179_run80 := by decide +kernel

private theorem box36647_6_gram179_run : box36647_6_gram177_right.bind (run row36647Orientation.signs 85 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a942656194a9649154a4526152425185a682a642a621a69276a465a26595647652) = box36647_6_gram179_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a942656194a9649154a4526152425185a682a642a621a69276a465a26595647652 box36647_6_gram179_run0_eq (run_from_eq row36647Orientation.signs 8 69 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a942656194a9649154a4526152425185a6 box36647_6_gram179_run8_eq (run_from_eq row36647Orientation.signs 8 61 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a9 box36647_6_gram179_run16_eq (run_from_eq row36647Orientation.signs 8 53 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562 box36647_6_gram179_run24_eq (run_from_eq row36647Orientation.signs 8 45 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152 box36647_6_gram179_run32_eq (run_from_eq row36647Orientation.signs 8 37 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021 box36647_6_gram179_run40_eq (run_from_eq row36647Orientation.signs 8 29 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a998549154 box36647_6_gram179_run48_eq (run_from_eq row36647Orientation.signs 8 21 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1 box36647_6_gram179_run56_eq (run_from_eq row36647Orientation.signs 8 13 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a961312082103210 box36647_6_gram179_run64_eq (run_from_eq row36647Orientation.signs 8 5 0xa120a210a1652154a0836152a3428041a021321043a842962154 box36647_6_gram179_run72_eq (box36647_6_gram179_run80_eq))))))))))

def box36647_6_gram179 : Tree 11 := .close 85 0xa120a210a1652154a0836152a3428041a021321043a842962154a3929382a45292a1a96131208210321082a942969854915481548054956292a1a961405180413120321085a99854915495626152854292a1a961506140515021312082a981a998549154215495626152954292a1a96142516194915421549562a06261526052954292a1a961425121a942656194a9649154a4526152425185a682a642a621a69276a465a26595647652
private theorem box36647_6_gram179_checked : box36647_6_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram177_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram179_run (by decide +kernel)

def box36647_6_gram177 : Tree 11 := .split 3 0x619491549564 5 6 (133628207861626) box36647_6_gram178 box36647_6_gram179
private theorem box36647_6_gram177_checked : box36647_6_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram176_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram177_run box36647_6_gram177_left_eq box36647_6_gram177_right_eq box36647_6_gram178_checked box36647_6_gram179_checked

private def box36647_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram176_right.bind (run row36647Orientation.signs 8 0x429691542154956292a1a96142969154956292a1a96161522154a05250213120429692a1a961615242512154425121a9429692a1a961615221a9a961619491549564))).map Grid.toRows)
private def box36647_6_gram180_run0 : Option (Grid 11) := box36647_6_gram180_run0Rows.map Grid.ofRows
private theorem box36647_6_gram180_run0_eq : (box36647_6_gram176_right.bind (run row36647Orientation.signs 8 0x429691542154956292a1a96142969154956292a1a96161522154a05250213120429692a1a961615242512154425121a9429692a1a961615221a9a961619491549564)) = box36647_6_gram180_run0 := by decide +kernel

private def box36647_6_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram180_run0.bind (run row36647Orientation.signs 8 0x429691542154956292a1a96142969154956292a1a96161522154a05250213120429692a1a961615242512154425121a94296))).map Grid.toRows)
private def box36647_6_gram180_run8 : Option (Grid 11) := box36647_6_gram180_run8Rows.map Grid.ofRows
private theorem box36647_6_gram180_run8_eq : (box36647_6_gram180_run0.bind (run row36647Orientation.signs 8 0x429691542154956292a1a96142969154956292a1a96161522154a05250213120429692a1a961615242512154425121a94296)) = box36647_6_gram180_run8 := by decide +kernel

private def box36647_6_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram180_run8.bind (run row36647Orientation.signs 8 0x429691542154956292a1a96142969154956292a1a96161522154a052502131204296))).map Grid.toRows)
private def box36647_6_gram180_run16 : Option (Grid 11) := box36647_6_gram180_run16Rows.map Grid.ofRows
private theorem box36647_6_gram180_run16_eq : (box36647_6_gram180_run8.bind (run row36647Orientation.signs 8 0x429691542154956292a1a96142969154956292a1a96161522154a052502131204296)) = box36647_6_gram180_run16 := by decide +kernel

private def box36647_6_gram180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram180_run16.bind (run row36647Orientation.signs 8 0x429691542154956292a1a961429691549562))).map Grid.toRows)
private def box36647_6_gram180_run24 : Option (Grid 11) := box36647_6_gram180_run24Rows.map Grid.ofRows
private theorem box36647_6_gram180_run24_eq : (box36647_6_gram180_run16.bind (run row36647Orientation.signs 8 0x429691542154956292a1a961429691549562)) = box36647_6_gram180_run24 := by decide +kernel

private def box36647_6_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram180_run24.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_6_gram180_run32 : Option (Grid 11) := box36647_6_gram180_run32Rows.map Grid.ofRows
private theorem box36647_6_gram180_run32_eq : (box36647_6_gram180_run24.bind (run row36647Orientation.signs 1 0x4296)) = box36647_6_gram180_run32 := by decide +kernel

private theorem box36647_6_gram180_run : box36647_6_gram176_right.bind (run row36647Orientation.signs 33 0x429691542154956292a1a96142969154956292a1a96161522154a05250213120429692a1a961615242512154425121a9429692a1a961615221a9a961619491549564) = box36647_6_gram180_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x429691542154956292a1a96142969154956292a1a96161522154a05250213120429692a1a961615242512154425121a9429692a1a961615221a9a961619491549564 box36647_6_gram180_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x429691542154956292a1a96142969154956292a1a96161522154a05250213120429692a1a961615242512154425121a94296 box36647_6_gram180_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x429691542154956292a1a96142969154956292a1a96161522154a052502131204296 box36647_6_gram180_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x429691542154956292a1a961429691549562 box36647_6_gram180_run24_eq (box36647_6_gram180_run32_eq))))

private def box36647_6_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram180_run32 0 0 5 6 (133628207861626) false).map Grid.toRows)
private def box36647_6_gram180_left : Option (Grid 11) := box36647_6_gram180_leftRows.map Grid.ofRows
private theorem box36647_6_gram180_left_eq : splitChild? row36647Orientation.signs box36647_6_gram180_run32 0 0 5 6 (133628207861626) false = box36647_6_gram180_left := by decide +kernel

private def box36647_6_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram180_run32 0 0 5 6 (133628207861626) true).map Grid.toRows)
private def box36647_6_gram180_right : Option (Grid 11) := box36647_6_gram180_rightRows.map Grid.ofRows
private theorem box36647_6_gram180_right_eq : splitChild? row36647Orientation.signs box36647_6_gram180_run32 0 0 5 6 (133628207861626) true = box36647_6_gram180_right := by decide +kernel

private def box36647_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram180_left.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a16591549562615292a1a961502131203210915421549562a752a452615292a185a6a465a2654265))).map Grid.toRows)
private def box36647_6_gram181_run0 : Option (Grid 11) := box36647_6_gram181_run0Rows.map Grid.ofRows
private theorem box36647_6_gram181_run0_eq : (box36647_6_gram180_left.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a16591549562615292a1a961502131203210915421549562a752a452615292a185a6a465a2654265)) = box36647_6_gram181_run0 := by decide +kernel

private def box36647_6_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram181_run0.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a16591549562615292a1a961502131203210915421549562))).map Grid.toRows)
private def box36647_6_gram181_run8 : Option (Grid 11) := box36647_6_gram181_run8Rows.map Grid.ofRows
private theorem box36647_6_gram181_run8_eq : (box36647_6_gram181_run0.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a16591549562615292a1a961502131203210915421549562)) = box36647_6_gram181_run8 := by decide +kernel

private def box36647_6_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram181_run8.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a165915495626152))).map Grid.toRows)
private def box36647_6_gram181_run16 : Option (Grid 11) := box36647_6_gram181_run16Rows.map Grid.ofRows
private theorem box36647_6_gram181_run16_eq : (box36647_6_gram181_run8.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a165915495626152)) = box36647_6_gram181_run16 := by decide +kernel

private def box36647_6_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram181_run16.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1))).map Grid.toRows)
private def box36647_6_gram181_run24 : Option (Grid 11) := box36647_6_gram181_run24Rows.map Grid.ofRows
private theorem box36647_6_gram181_run24_eq : (box36647_6_gram181_run16.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1)) = box36647_6_gram181_run24 := by decide +kernel

private def box36647_6_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram181_run24.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1))).map Grid.toRows)
private def box36647_6_gram181_run32 : Option (Grid 11) := box36647_6_gram181_run32Rows.map Grid.ofRows
private theorem box36647_6_gram181_run32_eq : (box36647_6_gram181_run24.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1)) = box36647_6_gram181_run32 := by decide +kernel

private def box36647_6_gram181_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram181_run32.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a96131203210))).map Grid.toRows)
private def box36647_6_gram181_run40 : Option (Grid 11) := box36647_6_gram181_run40Rows.map Grid.ofRows
private theorem box36647_6_gram181_run40_eq : (box36647_6_gram181_run32.bind (run row36647Orientation.signs 8 0xa120a083a342804143a8a34243a84296a39293a192a1a96131203210)) = box36647_6_gram181_run40 := by decide +kernel

private def box36647_6_gram181_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram181_run40.bind (run row36647Orientation.signs 6 0xa120a083a342804143a8a342))).map Grid.toRows)
private def box36647_6_gram181_run48 : Option (Grid 11) := box36647_6_gram181_run48Rows.map Grid.ofRows
private theorem box36647_6_gram181_run48_eq : (box36647_6_gram181_run40.bind (run row36647Orientation.signs 6 0xa120a083a342804143a8a342)) = box36647_6_gram181_run48 := by decide +kernel

private theorem box36647_6_gram181_run : box36647_6_gram180_left.bind (run row36647Orientation.signs 54 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a16591549562615292a1a961502131203210915421549562a752a452615292a185a6a465a2654265) = box36647_6_gram181_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a16591549562615292a1a961502131203210915421549562a752a452615292a185a6a465a2654265 box36647_6_gram181_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a16591549562615292a1a961502131203210915421549562 box36647_6_gram181_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a165915495626152 box36647_6_gram181_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1 box36647_6_gram181_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1 box36647_6_gram181_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a083a342804143a8a34243a84296a39293a192a1a96131203210 box36647_6_gram181_run40_eq (box36647_6_gram181_run48_eq))))))

def box36647_6_gram181 : Tree 11 := .close 54 0xa120a083a342804143a8a34243a84296a39293a192a1a9613120321081a9927676a598549154a792956292a1a96140513120321085a99154956292a1a961a02131203210a16591549562615292a1a961502131203210915421549562a752a452615292a185a6a465a2654265
private theorem box36647_6_gram181_checked : box36647_6_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram180_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram181_run (by decide +kernel)

private def box36647_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram180_right.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120321082a982a642969276a26592549154215495627652615292a1a96131203210))).map Grid.toRows)
private def box36647_6_gram182_run0 : Option (Grid 11) := box36647_6_gram182_run0Rows.map Grid.ofRows
private theorem box36647_6_gram182_run0_eq : (box36647_6_gram180_right.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120321082a982a642969276a26592549154215495627652615292a1a96131203210)) = box36647_6_gram182_run0 := by decide +kernel

private def box36647_6_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram182_run0.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120321082a982a642969276a26592549154))).map Grid.toRows)
private def box36647_6_gram182_run8 : Option (Grid 11) := box36647_6_gram182_run8Rows.map Grid.ofRows
private theorem box36647_6_gram182_run8_eq : (box36647_6_gram182_run0.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120321082a982a642969276a26592549154)) = box36647_6_gram182_run8 := by decide +kernel

private def box36647_6_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram182_run8.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120))).map Grid.toRows)
private def box36647_6_gram182_run16 : Option (Grid 11) := box36647_6_gram182_run16Rows.map Grid.ofRows
private theorem box36647_6_gram182_run16_eq : (box36647_6_gram182_run8.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120)) = box36647_6_gram182_run16 := by decide +kernel

private def box36647_6_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram182_run16.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a942969854))).map Grid.toRows)
private def box36647_6_gram182_run24 : Option (Grid 11) := box36647_6_gram182_run24Rows.map Grid.ofRows
private theorem box36647_6_gram182_run24_eq : (box36647_6_gram182_run16.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a942969854)) = box36647_6_gram182_run24 := by decide +kernel

private def box36647_6_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram182_run24.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1))).map Grid.toRows)
private def box36647_6_gram182_run32 : Option (Grid 11) := box36647_6_gram182_run32Rows.map Grid.ofRows
private theorem box36647_6_gram182_run32_eq : (box36647_6_gram182_run24.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1)) = box36647_6_gram182_run32 := by decide +kernel

private def box36647_6_gram182_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram182_run32.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a842969854))).map Grid.toRows)
private def box36647_6_gram182_run40 : Option (Grid 11) := box36647_6_gram182_run40Rows.map Grid.ofRows
private theorem box36647_6_gram182_run40_eq : (box36647_6_gram182_run32.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021321081a943a842969854)) = box36647_6_gram182_run40 := by decide +kernel

private def box36647_6_gram182_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram182_run40.bind (run row36647Orientation.signs 6 0xa120a210a1652154a0836152))).map Grid.toRows)
private def box36647_6_gram182_run48 : Option (Grid 11) := box36647_6_gram182_run48Rows.map Grid.ofRows
private theorem box36647_6_gram182_run48_eq : (box36647_6_gram182_run40.bind (run row36647Orientation.signs 6 0xa120a210a1652154a0836152)) = box36647_6_gram182_run48 := by decide +kernel

private theorem box36647_6_gram182_run : box36647_6_gram180_right.bind (run row36647Orientation.signs 54 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120321082a982a642969276a26592549154215495627652615292a1a96131203210) = box36647_6_gram182_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120321082a982a642969276a26592549154215495627652615292a1a96131203210 box36647_6_gram182_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120321082a982a642969276a26592549154 box36647_6_gram182_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120 box36647_6_gram182_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a942969854 box36647_6_gram182_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1 box36647_6_gram182_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a210a1652154a0836152a3428041a021321081a943a842969854 box36647_6_gram182_run40_eq (box36647_6_gram182_run48_eq))))))

def box36647_6_gram182 : Tree 11 := .close 54 0xa120a210a1652154a0836152a3428041a021321081a943a84296985491542154a492a3929562a45293a192a1a961405150213120321085a9429698549154215495626152854292a1a9613120321082a982a642969276a26592549154215495627652615292a1a96131203210
private theorem box36647_6_gram182_checked : box36647_6_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram180_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram182_run (by decide +kernel)

def box36647_6_gram180 : Tree 11 := .split 33 0x429691542154956292a1a96142969154956292a1a96161522154a05250213120429692a1a961615242512154425121a9429692a1a961615221a9a961619491549564 5 6 (133628207861626) box36647_6_gram181 box36647_6_gram182
private theorem box36647_6_gram180_checked : box36647_6_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram176_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram180_run box36647_6_gram180_left_eq box36647_6_gram180_right_eq box36647_6_gram181_checked box36647_6_gram182_checked

def box36647_6_gram176 : Tree 11 := .split 5 0xa964986442a6a4968694 4 5 (57309910024795) box36647_6_gram177 box36647_6_gram180
private theorem box36647_6_gram176_checked : box36647_6_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram175_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram176_run box36647_6_gram176_left_eq box36647_6_gram176_right_eq box36647_6_gram177_checked box36647_6_gram180_checked

private def box36647_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram175_right.bind (run row36647Orientation.signs 7 0x615221a66194915442a6a9649564))).map Grid.toRows)
private def box36647_6_gram183_run0 : Option (Grid 11) := box36647_6_gram183_run0Rows.map Grid.ofRows
private theorem box36647_6_gram183_run0_eq : (box36647_6_gram175_right.bind (run row36647Orientation.signs 7 0x615221a66194915442a6a9649564)) = box36647_6_gram183_run0 := by decide +kernel

private theorem box36647_6_gram183_run : box36647_6_gram175_right.bind (run row36647Orientation.signs 7 0x615221a66194915442a6a9649564) = box36647_6_gram183_run0 :=
  box36647_6_gram183_run0_eq

private def box36647_6_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram183_run0 0 0 4 5 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram183_left : Option (Grid 11) := box36647_6_gram183_leftRows.map Grid.ofRows
private theorem box36647_6_gram183_left_eq : splitChild? row36647Orientation.signs box36647_6_gram183_run0 0 0 4 5 (57309910024795) false = box36647_6_gram183_left := by decide +kernel

private def box36647_6_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram183_run0 0 0 4 5 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram183_right : Option (Grid 11) := box36647_6_gram183_rightRows.map Grid.ofRows
private theorem box36647_6_gram183_right_eq : splitChild? row36647Orientation.signs box36647_6_gram183_run0 0 0 4 5 (57309910024795) true = box36647_6_gram183_right := by decide +kernel

private def box36647_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram183_left.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_6_gram184_run0 : Option (Grid 11) := box36647_6_gram184_run0Rows.map Grid.ofRows
private theorem box36647_6_gram184_run0_eq : (box36647_6_gram183_left.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_6_gram184_run0 := by decide +kernel

private theorem box36647_6_gram184_run : box36647_6_gram183_left.bind (run row36647Orientation.signs 3 0x654242514265) = box36647_6_gram184_run0 :=
  box36647_6_gram184_run0_eq

def box36647_6_gram184 : Tree 11 := .close 3 0x654242514265
private theorem box36647_6_gram184_checked : box36647_6_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram183_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram184_run (by decide +kernel)

private def box36647_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram183_right.bind (run row36647Orientation.signs 8 0x61545462645242a6a465a492a452615292a1a961425121a661949154))).map Grid.toRows)
private def box36647_6_gram185_run0 : Option (Grid 11) := box36647_6_gram185_run0Rows.map Grid.ofRows
private theorem box36647_6_gram185_run0_eq : (box36647_6_gram183_right.bind (run row36647Orientation.signs 8 0x61545462645242a6a465a492a452615292a1a961425121a661949154)) = box36647_6_gram185_run0 := by decide +kernel

private def box36647_6_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram185_run0.bind (run row36647Orientation.signs 6 0x61545462645242a6a465a492))).map Grid.toRows)
private def box36647_6_gram185_run8 : Option (Grid 11) := box36647_6_gram185_run8Rows.map Grid.ofRows
private theorem box36647_6_gram185_run8_eq : (box36647_6_gram185_run0.bind (run row36647Orientation.signs 6 0x61545462645242a6a465a492)) = box36647_6_gram185_run8 := by decide +kernel

private theorem box36647_6_gram185_run : box36647_6_gram183_right.bind (run row36647Orientation.signs 14 0x61545462645242a6a465a492a452615292a1a961425121a661949154) = box36647_6_gram185_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x61545462645242a6a465a492a452615292a1a961425121a661949154 box36647_6_gram185_run0_eq (box36647_6_gram185_run8_eq)

def box36647_6_gram185 : Tree 11 := .close 14 0x61545462645242a6a465a492a452615292a1a961425121a661949154
private theorem box36647_6_gram185_checked : box36647_6_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram183_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram185_run (by decide +kernel)

def box36647_6_gram183 : Tree 11 := .split 7 0x615221a66194915442a6a9649564 4 5 (57309910024795) box36647_6_gram184 box36647_6_gram185
private theorem box36647_6_gram183_checked : box36647_6_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram175_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram183_run box36647_6_gram183_left_eq box36647_6_gram183_right_eq box36647_6_gram184_checked box36647_6_gram185_checked

def box36647_6_gram175 : Tree 11 := .split 5 0x6152927621a5a2657652 4 6 (-171787356780043) box36647_6_gram176 box36647_6_gram183
private theorem box36647_6_gram175_checked : box36647_6_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram165_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram175_run box36647_6_gram175_left_eq box36647_6_gram175_right_eq box36647_6_gram176_checked box36647_6_gram183_checked

def box36647_6_gram165 : Tree 11 := .split 0 0x0 5 6 (120908491555488) box36647_6_gram166 box36647_6_gram175
theorem box36647_6_gram165_checked : box36647_6_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram164_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram165_run box36647_6_gram165_left_eq box36647_6_gram165_right_eq box36647_6_gram166_checked box36647_6_gram175_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
