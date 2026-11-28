module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram118_right.bind (run row36647Orientation.signs 8 0x426595649154615464526152654242656194645265424251))).map Grid.toRows)
private def box36647_13_gram146_run0 : Option (Grid 11) := box36647_13_gram146_run0Rows.map Grid.ofRows
private theorem box36647_13_gram146_run0_eq : (box36647_13_gram118_right.bind (run row36647Orientation.signs 8 0x426595649154615464526152654242656194645265424251)) = box36647_13_gram146_run0 := by decide +kernel

private def box36647_13_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram146_run0.bind (run row36647Orientation.signs 4 0x4265956491546154))).map Grid.toRows)
private def box36647_13_gram146_run8 : Option (Grid 11) := box36647_13_gram146_run8Rows.map Grid.ofRows
private theorem box36647_13_gram146_run8_eq : (box36647_13_gram146_run0.bind (run row36647Orientation.signs 4 0x4265956491546154)) = box36647_13_gram146_run8 := by decide +kernel

private theorem box36647_13_gram146_run : box36647_13_gram118_right.bind (run row36647Orientation.signs 12 0x426595649154615464526152654242656194645265424251) = box36647_13_gram146_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x426595649154615464526152654242656194645265424251 box36647_13_gram146_run0_eq (box36647_13_gram146_run8_eq)

private def box36647_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram146_run8 0 0 4 6 (-134146224727735) false).map Grid.toRows)
private def box36647_13_gram146_left : Option (Grid 11) := box36647_13_gram146_leftRows.map Grid.ofRows
private theorem box36647_13_gram146_left_eq : splitChild? row36647Orientation.signs box36647_13_gram146_run8 0 0 4 6 (-134146224727735) false = box36647_13_gram146_left := by decide +kernel

private def box36647_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram146_run8 0 0 4 6 (-134146224727735) true).map Grid.toRows)
private def box36647_13_gram146_right : Option (Grid 11) := box36647_13_gram146_rightRows.map Grid.ofRows
private theorem box36647_13_gram146_right_eq : splitChild? row36647Orientation.signs box36647_13_gram146_run8 0 0 4 6 (-134146224727735) true = box36647_13_gram146_right := by decide +kernel

private def box36647_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram146_left.bind (run row36647Orientation.signs 5 0x81949864956491646542))).map Grid.toRows)
private def box36647_13_gram147_run0 : Option (Grid 11) := box36647_13_gram147_run0Rows.map Grid.ofRows
private theorem box36647_13_gram147_run0_eq : (box36647_13_gram146_left.bind (run row36647Orientation.signs 5 0x81949864956491646542)) = box36647_13_gram147_run0 := by decide +kernel

private theorem box36647_13_gram147_run : box36647_13_gram146_left.bind (run row36647Orientation.signs 5 0x81949864956491646542) = box36647_13_gram147_run0 :=
  box36647_13_gram147_run0_eq

private def box36647_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram147_run0 0 0 5 6 (67849611004324) false).map Grid.toRows)
private def box36647_13_gram147_left : Option (Grid 11) := box36647_13_gram147_leftRows.map Grid.ofRows
private theorem box36647_13_gram147_left_eq : splitChild? row36647Orientation.signs box36647_13_gram147_run0 0 0 5 6 (67849611004324) false = box36647_13_gram147_left := by decide +kernel

private def box36647_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram147_run0 0 0 5 6 (67849611004324) true).map Grid.toRows)
private def box36647_13_gram147_right : Option (Grid 11) := box36647_13_gram147_rightRows.map Grid.ofRows
private theorem box36647_13_gram147_right_eq : splitChild? row36647Orientation.signs box36647_13_gram147_run0 0 0 5 6 (67849611004324) true = box36647_13_gram147_right := by decide +kernel

private def box36647_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram147_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a9725474929842904182a982a5a9649264a461925140515021a465a265426521658564916461546152))).map Grid.toRows)
private def box36647_13_gram148_run0 : Option (Grid 11) := box36647_13_gram148_run0Rows.map Grid.ofRows
private theorem box36647_13_gram148_run0_eq : (box36647_13_gram147_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a9725474929842904182a982a5a9649264a461925140515021a465a265426521658564916461546152)) = box36647_13_gram148_run0 := by decide +kernel

private def box36647_13_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram148_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a9725474929842904182a982a5a9649264a461925140515021))).map Grid.toRows)
private def box36647_13_gram148_run8 : Option (Grid 11) := box36647_13_gram148_run8Rows.map Grid.ofRows
private theorem box36647_13_gram148_run8_eq : (box36647_13_gram148_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a9725474929842904182a982a5a9649264a461925140515021)) = box36647_13_gram148_run8 := by decide +kernel

private def box36647_13_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram148_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a97254749298429041))).map Grid.toRows)
private def box36647_13_gram148_run16 : Option (Grid 11) := box36647_13_gram148_run16Rows.map Grid.ofRows
private theorem box36647_13_gram148_run16_eq : (box36647_13_gram148_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a97254749298429041)) = box36647_13_gram148_run16 := by decide +kernel

private def box36647_13_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram148_run16.bind (run row36647Orientation.signs 5 0x72107254715470837492))).map Grid.toRows)
private def box36647_13_gram148_run24 : Option (Grid 11) := box36647_13_gram148_run24Rows.map Grid.ofRows
private theorem box36647_13_gram148_run24_eq : (box36647_13_gram148_run16.bind (run row36647Orientation.signs 5 0x72107254715470837492)) = box36647_13_gram148_run24 := by decide +kernel

private theorem box36647_13_gram148_run : box36647_13_gram147_left.bind (run row36647Orientation.signs 29 0x7210725471547083749280929842874282a9725474929842904182a982a5a9649264a461925140515021a465a265426521658564916461546152) = box36647_13_gram148_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x7210725471547083749280929842874282a9725474929842904182a982a5a9649264a461925140515021a465a265426521658564916461546152 box36647_13_gram148_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x7210725471547083749280929842874282a9725474929842904182a982a5a9649264a461925140515021 box36647_13_gram148_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x7210725471547083749280929842874282a97254749298429041 box36647_13_gram148_run16_eq (box36647_13_gram148_run24_eq)))

def box36647_13_gram148 : Tree 11 := .close 29 0x7210725471547083749280929842874282a9725474929842904182a982a5a9649264a461925140515021a465a265426521658564916461546152
private theorem box36647_13_gram148_checked : box36647_13_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram147_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram148_run (by decide +kernel)

private def box36647_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram147_right.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452645286a154614251405165415021a26542652165926481649254615454626152))).map Grid.toRows)
private def box36647_13_gram149_run0 : Option (Grid 11) := box36647_13_gram149_run0Rows.map Grid.ofRows
private theorem box36647_13_gram149_run0_eq : (box36647_13_gram147_right.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452645286a154614251405165415021a26542652165926481649254615454626152)) = box36647_13_gram149_run0 := by decide +kernel

private def box36647_13_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram149_run0.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452645286a154614251405165415021a265))).map Grid.toRows)
private def box36647_13_gram149_run8 : Option (Grid 11) := box36647_13_gram149_run8Rows.map Grid.ofRows
private theorem box36647_13_gram149_run8_eq : (box36647_13_gram149_run0.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452645286a154614251405165415021a265)) = box36647_13_gram149_run8 := by decide +kernel

private def box36647_13_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram149_run8.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452))).map Grid.toRows)
private def box36647_13_gram149_run16 : Option (Grid 11) := box36647_13_gram149_run16Rows.map Grid.ofRows
private theorem box36647_13_gram149_run16_eq : (box36647_13_gram149_run8.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452)) = box36647_13_gram149_run16 := by decide +kernel

private def box36647_13_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram149_run16.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a964))).map Grid.toRows)
private def box36647_13_gram149_run24 : Option (Grid 11) := box36647_13_gram149_run24Rows.map Grid.ofRows
private theorem box36647_13_gram149_run24_eq : (box36647_13_gram149_run16.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a964)) = box36647_13_gram149_run24 := by decide +kernel

private def box36647_13_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram149_run24.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021))).map Grid.toRows)
private def box36647_13_gram149_run32 : Option (Grid 11) := box36647_13_gram149_run32Rows.map Grid.ofRows
private theorem box36647_13_gram149_run32_eq : (box36647_13_gram149_run24.bind (run row36647Orientation.signs 8 0x7043749243924382937270424251405150214021)) = box36647_13_gram149_run32 := by decide +kernel

private def box36647_13_gram149_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram149_run32.bind (run row36647Orientation.signs 2 0x70437492))).map Grid.toRows)
private def box36647_13_gram149_run40 : Option (Grid 11) := box36647_13_gram149_run40Rows.map Grid.ofRows
private theorem box36647_13_gram149_run40_eq : (box36647_13_gram149_run32.bind (run row36647Orientation.signs 2 0x70437492)) = box36647_13_gram149_run40 := by decide +kernel

private theorem box36647_13_gram149_run : box36647_13_gram147_right.bind (run row36647Orientation.signs 42 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452645286a154614251405165415021a26542652165926481649254615454626152) = box36647_13_gram149_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452645286a154614251405165415021a26542652165926481649254615454626152 box36647_13_gram149_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452645286a154614251405165415021a265 box36647_13_gram149_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452 box36647_13_gram149_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a964 box36647_13_gram149_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x7043749243924382937270424251405150214021 box36647_13_gram149_run32_eq (box36647_13_gram149_run40_eq)))))

def box36647_13_gram149 : Tree 11 := .close 42 0x7043749243924382937270424251405150214021327082a943a87496a26542652165a9649864926476547254615470547492a452645286a154614251405165415021a26542652165926481649254615454626152
private theorem box36647_13_gram149_checked : box36647_13_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram147_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram149_run (by decide +kernel)

def box36647_13_gram147 : Tree 11 := .split 5 0x81949864956491646542 5 6 (67849611004324) box36647_13_gram148 box36647_13_gram149
private theorem box36647_13_gram147_checked : box36647_13_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram146_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram147_run box36647_13_gram147_left_eq box36647_13_gram147_right_eq box36647_13_gram148_checked box36647_13_gram149_checked

private def box36647_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram146_right.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a961546164514251905140516541502182a5a26542652165956485649264916492546154546264526152654254616541))).map Grid.toRows)
private def box36647_13_gram150_run0 : Option (Grid 11) := box36647_13_gram150_run0Rows.map Grid.ofRows
private theorem box36647_13_gram150_run0_eq : (box36647_13_gram146_right.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a961546164514251905140516541502182a5a26542652165956485649264916492546154546264526152654254616541)) = box36647_13_gram150_run0 := by decide +kernel

private def box36647_13_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram150_run0.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a961546164514251905140516541502182a5a265426521659564856492649164))).map Grid.toRows)
private def box36647_13_gram150_run8 : Option (Grid 11) := box36647_13_gram150_run8Rows.map Grid.ofRows
private theorem box36647_13_gram150_run8_eq : (box36647_13_gram150_run0.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a961546164514251905140516541502182a5a265426521659564856492649164)) = box36647_13_gram150_run8 := by decide +kernel

private def box36647_13_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram150_run8.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a9615461645142519051405165415021))).map Grid.toRows)
private def box36647_13_gram150_run16 : Option (Grid 11) := box36647_13_gram150_run16Rows.map Grid.ofRows
private theorem box36647_13_gram150_run16_eq : (box36647_13_gram150_run8.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a9615461645142519051405165415021)) = box36647_13_gram150_run16 := by decide +kernel

private def box36647_13_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram150_run16.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542))).map Grid.toRows)
private def box36647_13_gram150_run24 : Option (Grid 11) := box36647_13_gram150_run24Rows.map Grid.ofRows
private theorem box36647_13_gram150_run24_eq : (box36647_13_gram150_run16.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542)) = box36647_13_gram150_run24 := by decide +kernel

private def box36647_13_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram150_run24.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a96595649264725490547054708387927492))).map Grid.toRows)
private def box36647_13_gram150_run32 : Option (Grid 11) := box36647_13_gram150_run32Rows.map Grid.ofRows
private theorem box36647_13_gram150_run32_eq : (box36647_13_gram150_run24.bind (run row36647Orientation.signs 8 0x874287323270873082a980a9a96595649264725490547054708387927492)) = box36647_13_gram150_run32 := by decide +kernel

private def box36647_13_gram150_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram150_run32.bind (run row36647Orientation.signs 7 0x874287323270873082a980a9a965))).map Grid.toRows)
private def box36647_13_gram150_run40 : Option (Grid 11) := box36647_13_gram150_run40Rows.map Grid.ofRows
private theorem box36647_13_gram150_run40_eq : (box36647_13_gram150_run32.bind (run row36647Orientation.signs 7 0x874287323270873082a980a9a965)) = box36647_13_gram150_run40 := by decide +kernel

private theorem box36647_13_gram150_run : box36647_13_gram146_right.bind (run row36647Orientation.signs 47 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a961546164514251905140516541502182a5a26542652165956485649264916492546154546264526152654254616541) = box36647_13_gram150_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a961546164514251905140516541502182a5a26542652165956485649264916492546154546264526152654254616541 box36647_13_gram150_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a961546164514251905140516541502182a5a265426521659564856492649164 box36647_13_gram150_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a9615461645142519051405165415021 box36647_13_gram150_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542 box36647_13_gram150_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x874287323270873082a980a9a96595649264725490547054708387927492 box36647_13_gram150_run32_eq (box36647_13_gram150_run40_eq)))))

def box36647_13_gram150 : Tree 11 := .close 47 0x874287323270873082a980a9a965956492647254905470547083879274928092a062906264526052405298429542a961546164514251905140516541502182a5a26542652165956485649264916492546154546264526152654254616541
private theorem box36647_13_gram150_checked : box36647_13_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram146_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram150_run (by decide +kernel)

def box36647_13_gram146 : Tree 11 := .split 12 0x426595649154615464526152654242656194645265424251 4 6 (-134146224727735) box36647_13_gram147 box36647_13_gram150
theorem box36647_13_gram146_checked : box36647_13_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram118_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram146_run box36647_13_gram146_left_eq box36647_13_gram146_right_eq box36647_13_gram147_checked box36647_13_gram150_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
