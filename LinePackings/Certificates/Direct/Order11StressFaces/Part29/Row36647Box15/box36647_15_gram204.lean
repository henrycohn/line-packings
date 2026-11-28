module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram166_right.bind (run row36647Orientation.signs 8 0x9154425121a6a265619495649154615265424251))).map Grid.toRows)
private def box36647_15_gram204_run0 : Option (Grid 11) := box36647_15_gram204_run0Rows.map Grid.ofRows
private theorem box36647_15_gram204_run0_eq : (box36647_15_gram166_right.bind (run row36647Orientation.signs 8 0x9154425121a6a265619495649154615265424251)) = box36647_15_gram204_run0 := by decide +kernel

private def box36647_15_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram204_run0.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_15_gram204_run8 : Option (Grid 11) := box36647_15_gram204_run8Rows.map Grid.ofRows
private theorem box36647_15_gram204_run8_eq : (box36647_15_gram204_run0.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_15_gram204_run8 := by decide +kernel

private theorem box36647_15_gram204_run : box36647_15_gram166_right.bind (run row36647Orientation.signs 10 0x9154425121a6a265619495649154615265424251) = box36647_15_gram204_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x9154425121a6a265619495649154615265424251 box36647_15_gram204_run0_eq (box36647_15_gram204_run8_eq)

private def box36647_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram204_run8 0 0 4 6 (-132781454310587) false).map Grid.toRows)
private def box36647_15_gram204_left : Option (Grid 11) := box36647_15_gram204_leftRows.map Grid.ofRows
private theorem box36647_15_gram204_left_eq : splitChild? row36647Orientation.signs box36647_15_gram204_run8 0 0 4 6 (-132781454310587) false = box36647_15_gram204_left := by decide +kernel

private def box36647_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram204_run8 0 0 4 6 (-132781454310587) true).map Grid.toRows)
private def box36647_15_gram204_right : Option (Grid 11) := box36647_15_gram204_rightRows.map Grid.ofRows
private theorem box36647_15_gram204_right_eq : splitChild? row36647Orientation.signs box36647_15_gram204_run8 0 0 4 6 (-132781454310587) true = box36647_15_gram204_right := by decide +kernel

private def box36647_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram204_left.bind (run row36647Orientation.signs 6 0x986465424265654242656542))).map Grid.toRows)
private def box36647_15_gram205_run0 : Option (Grid 11) := box36647_15_gram205_run0Rows.map Grid.ofRows
private theorem box36647_15_gram205_run0_eq : (box36647_15_gram204_left.bind (run row36647Orientation.signs 6 0x986465424265654242656542)) = box36647_15_gram205_run0 := by decide +kernel

private theorem box36647_15_gram205_run : box36647_15_gram204_left.bind (run row36647Orientation.signs 6 0x986465424265654242656542) = box36647_15_gram205_run0 :=
  box36647_15_gram205_run0_eq

private def box36647_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram205_run0 0 0 5 6 (72732135869095) false).map Grid.toRows)
private def box36647_15_gram205_left : Option (Grid 11) := box36647_15_gram205_leftRows.map Grid.ofRows
private theorem box36647_15_gram205_left_eq : splitChild? row36647Orientation.signs box36647_15_gram205_run0 0 0 5 6 (72732135869095) false = box36647_15_gram205_left := by decide +kernel

private def box36647_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram205_run0 0 0 5 6 (72732135869095) true).map Grid.toRows)
private def box36647_15_gram205_right : Option (Grid 11) := box36647_15_gram205_rightRows.map Grid.ofRows
private theorem box36647_15_gram205_right_eq : splitChild? row36647Orientation.signs box36647_15_gram205_run0 0 0 5 6 (72732135869095) true = box36647_15_gram205_right := by decide +kernel

private def box36647_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram205_left.bind (run row36647Orientation.signs 8 0x3120725482737492874282a998647254749286a143a882a586a4a964856492649254a465a2654265216581949564916461546152))).map Grid.toRows)
private def box36647_15_gram206_run0 : Option (Grid 11) := box36647_15_gram206_run0Rows.map Grid.ofRows
private theorem box36647_15_gram206_run0_eq : (box36647_15_gram205_left.bind (run row36647Orientation.signs 8 0x3120725482737492874282a998647254749286a143a882a586a4a964856492649254a465a2654265216581949564916461546152)) = box36647_15_gram206_run0 := by decide +kernel

private def box36647_15_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram206_run0.bind (run row36647Orientation.signs 8 0x3120725482737492874282a998647254749286a143a882a586a4a964856492649254a465))).map Grid.toRows)
private def box36647_15_gram206_run8 : Option (Grid 11) := box36647_15_gram206_run8Rows.map Grid.ofRows
private theorem box36647_15_gram206_run8_eq : (box36647_15_gram206_run0.bind (run row36647Orientation.signs 8 0x3120725482737492874282a998647254749286a143a882a586a4a964856492649254a465)) = box36647_15_gram206_run8 := by decide +kernel

private def box36647_15_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram206_run8.bind (run row36647Orientation.signs 8 0x3120725482737492874282a998647254749286a1))).map Grid.toRows)
private def box36647_15_gram206_run16 : Option (Grid 11) := box36647_15_gram206_run16Rows.map Grid.ofRows
private theorem box36647_15_gram206_run16_eq : (box36647_15_gram206_run8.bind (run row36647Orientation.signs 8 0x3120725482737492874282a998647254749286a1)) = box36647_15_gram206_run16 := by decide +kernel

private def box36647_15_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram206_run16.bind (run row36647Orientation.signs 2 0x31207254))).map Grid.toRows)
private def box36647_15_gram206_run24 : Option (Grid 11) := box36647_15_gram206_run24Rows.map Grid.ofRows
private theorem box36647_15_gram206_run24_eq : (box36647_15_gram206_run16.bind (run row36647Orientation.signs 2 0x31207254)) = box36647_15_gram206_run24 := by decide +kernel

private theorem box36647_15_gram206_run : box36647_15_gram205_left.bind (run row36647Orientation.signs 26 0x3120725482737492874282a998647254749286a143a882a586a4a964856492649254a465a2654265216581949564916461546152) = box36647_15_gram206_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x3120725482737492874282a998647254749286a143a882a586a4a964856492649254a465a2654265216581949564916461546152 box36647_15_gram206_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x3120725482737492874282a998647254749286a143a882a586a4a964856492649254a465 box36647_15_gram206_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x3120725482737492874282a998647254749286a1 box36647_15_gram206_run16_eq (box36647_15_gram206_run24_eq)))

private def box36647_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram206_run24 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram206_left : Option (Grid 11) := box36647_15_gram206_leftRows.map Grid.ofRows
private theorem box36647_15_gram206_left_eq : splitChild? row36647Orientation.signs box36647_15_gram206_run24 0 0 4 5 (41473249224938) false = box36647_15_gram206_left := by decide +kernel

private def box36647_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram206_run24 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram206_right : Option (Grid 11) := box36647_15_gram206_rightRows.map Grid.ofRows
private theorem box36647_15_gram206_right_eq : splitChild? row36647Orientation.signs box36647_15_gram206_run24 0 0 4 5 (41473249224938) true = box36647_15_gram206_right := by decide +kernel

private def box36647_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram206_left.bind (run row36647Orientation.signs 8 0x7210725471547083807374928092984287429041702182a9a964986492647254715482737492a452874286a140515021426521659264725461544251))).map Grid.toRows)
private def box36647_15_gram207_run0 : Option (Grid 11) := box36647_15_gram207_run0Rows.map Grid.ofRows
private theorem box36647_15_gram207_run0_eq : (box36647_15_gram206_left.bind (run row36647Orientation.signs 8 0x7210725471547083807374928092984287429041702182a9a964986492647254715482737492a452874286a140515021426521659264725461544251)) = box36647_15_gram207_run0 := by decide +kernel

private def box36647_15_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram207_run0.bind (run row36647Orientation.signs 8 0x7210725471547083807374928092984287429041702182a9a964986492647254715482737492a452874286a1))).map Grid.toRows)
private def box36647_15_gram207_run8 : Option (Grid 11) := box36647_15_gram207_run8Rows.map Grid.ofRows
private theorem box36647_15_gram207_run8_eq : (box36647_15_gram207_run0.bind (run row36647Orientation.signs 8 0x7210725471547083807374928092984287429041702182a9a964986492647254715482737492a452874286a1)) = box36647_15_gram207_run8 := by decide +kernel

private def box36647_15_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram207_run8.bind (run row36647Orientation.signs 8 0x7210725471547083807374928092984287429041702182a9a9649864))).map Grid.toRows)
private def box36647_15_gram207_run16 : Option (Grid 11) := box36647_15_gram207_run16Rows.map Grid.ofRows
private theorem box36647_15_gram207_run16_eq : (box36647_15_gram207_run8.bind (run row36647Orientation.signs 8 0x7210725471547083807374928092984287429041702182a9a9649864)) = box36647_15_gram207_run16 := by decide +kernel

private def box36647_15_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram207_run16.bind (run row36647Orientation.signs 6 0x721072547154708380737492))).map Grid.toRows)
private def box36647_15_gram207_run24 : Option (Grid 11) := box36647_15_gram207_run24Rows.map Grid.ofRows
private theorem box36647_15_gram207_run24_eq : (box36647_15_gram207_run16.bind (run row36647Orientation.signs 6 0x721072547154708380737492)) = box36647_15_gram207_run24 := by decide +kernel

private theorem box36647_15_gram207_run : box36647_15_gram206_left.bind (run row36647Orientation.signs 30 0x7210725471547083807374928092984287429041702182a9a964986492647254715482737492a452874286a140515021426521659264725461544251) = box36647_15_gram207_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x7210725471547083807374928092984287429041702182a9a964986492647254715482737492a452874286a140515021426521659264725461544251 box36647_15_gram207_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x7210725471547083807374928092984287429041702182a9a964986492647254715482737492a452874286a1 box36647_15_gram207_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x7210725471547083807374928092984287429041702182a9a9649864 box36647_15_gram207_run16_eq (box36647_15_gram207_run24_eq)))

def box36647_15_gram207 : Tree 11 := .close 30 0x7210725471547083807374928092984287429041702182a9a964986492647254715482737492a452874286a140515021426521659264725461544251
private theorem box36647_15_gram207_checked : box36647_15_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram206_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram207_run (by decide +kernel)

private def box36647_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram206_right.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a96498649264a75476547254715474924372a4625462a4526452874265424251))).map Grid.toRows)
private def box36647_15_gram208_run0 : Option (Grid 11) := box36647_15_gram208_run0Rows.map Grid.ofRows
private theorem box36647_15_gram208_run0_eq : (box36647_15_gram206_right.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a96498649264a75476547254715474924372a4625462a4526452874265424251)) = box36647_15_gram208_run0 := by decide +kernel

private def box36647_15_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram208_run0.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a96498649264a7547654725471547492))).map Grid.toRows)
private def box36647_15_gram208_run8 : Option (Grid 11) := box36647_15_gram208_run8Rows.map Grid.ofRows
private theorem box36647_15_gram208_run8_eq : (box36647_15_gram208_run0.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a96498649264a7547654725471547492)) = box36647_15_gram208_run8 := by decide +kernel

private def box36647_15_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram208_run8.bind (run row36647Orientation.signs 6 0x8732321082a931a7a765a384))).map Grid.toRows)
private def box36647_15_gram208_run16 : Option (Grid 11) := box36647_15_gram208_run16Rows.map Grid.ofRows
private theorem box36647_15_gram208_run16_eq : (box36647_15_gram208_run8.bind (run row36647Orientation.signs 6 0x8732321082a931a7a765a384)) = box36647_15_gram208_run16 := by decide +kernel

private theorem box36647_15_gram208_run : box36647_15_gram206_right.bind (run row36647Orientation.signs 22 0x8732321082a931a7a765a384a96498649264a75476547254715474924372a4625462a4526452874265424251) = box36647_15_gram208_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x8732321082a931a7a765a384a96498649264a75476547254715474924372a4625462a4526452874265424251 box36647_15_gram208_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x8732321082a931a7a765a384a96498649264a7547654725471547492 box36647_15_gram208_run8_eq (box36647_15_gram208_run16_eq))

def box36647_15_gram208 : Tree 11 := .close 22 0x8732321082a931a7a765a384a96498649264a75476547254715474924372a4625462a4526452874265424251
private theorem box36647_15_gram208_checked : box36647_15_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram206_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram208_run (by decide +kernel)

def box36647_15_gram206 : Tree 11 := .split 26 0x3120725482737492874282a998647254749286a143a882a586a4a964856492649254a465a2654265216581949564916461546152 4 5 (41473249224938) box36647_15_gram207 box36647_15_gram208
private theorem box36647_15_gram206_checked : box36647_15_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram205_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram206_run box36647_15_gram206_left_eq box36647_15_gram206_right_eq box36647_15_gram207_checked box36647_15_gram208_checked

private def box36647_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram205_right.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a4526452615260525461925142514051954165415021a2654265216581949164615454626152))).map Grid.toRows)
private def box36647_15_gram209_run0 : Option (Grid 11) := box36647_15_gram209_run0Rows.map Grid.ofRows
private theorem box36647_15_gram209_run0_eq : (box36647_15_gram205_right.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a4526452615260525461925142514051954165415021a2654265216581949164615454626152)) = box36647_15_gram209_run0 := by decide +kernel

private def box36647_15_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram209_run0.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a4526452615260525461925142514051954165415021))).map Grid.toRows)
private def box36647_15_gram209_run8 : Option (Grid 11) := box36647_15_gram209_run8Rows.map Grid.ofRows
private theorem box36647_15_gram209_run8_eq : (box36647_15_gram209_run0.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a4526452615260525461925142514051954165415021)) = box36647_15_gram209_run8 := by decide +kernel

private def box36647_15_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram209_run8.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a45264526152))).map Grid.toRows)
private def box36647_15_gram209_run16 : Option (Grid 11) := box36647_15_gram209_run16Rows.map Grid.ofRows
private theorem box36647_15_gram209_run16_eq : (box36647_15_gram209_run8.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a45264526152)) = box36647_15_gram209_run16 := by decide +kernel

private def box36647_15_gram209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram209_run16.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a964986485649264))).map Grid.toRows)
private def box36647_15_gram209_run24 : Option (Grid 11) := box36647_15_gram209_run24Rows.map Grid.ofRows
private theorem box36647_15_gram209_run24_eq : (box36647_15_gram209_run16.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a964986485649264)) = box36647_15_gram209_run24 := by decide +kernel

private def box36647_15_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram209_run24.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a265))).map Grid.toRows)
private def box36647_15_gram209_run32 : Option (Grid 11) := box36647_15_gram209_run32Rows.map Grid.ofRows
private theorem box36647_15_gram209_run32_eq : (box36647_15_gram209_run24.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a265)) = box36647_15_gram209_run32 := by decide +kernel

private def box36647_15_gram209_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram209_run32.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a1546140614251))).map Grid.toRows)
private def box36647_15_gram209_run40 : Option (Grid 11) := box36647_15_gram209_run40Rows.map Grid.ofRows
private theorem box36647_15_gram209_run40_eq : (box36647_15_gram209_run32.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a1546140614251)) = box36647_15_gram209_run40 := by decide +kernel

private def box36647_15_gram209_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram209_run40.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062))).map Grid.toRows)
private def box36647_15_gram209_run48 : Option (Grid 11) := box36647_15_gram209_run48Rows.map Grid.ofRows
private theorem box36647_15_gram209_run48_eq : (box36647_15_gram209_run40.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062)) = box36647_15_gram209_run48 := by decide +kernel

private def box36647_15_gram209_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram209_run48.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a9648764))).map Grid.toRows)
private def box36647_15_gram209_run56 : Option (Grid 11) := box36647_15_gram209_run56Rows.map Grid.ofRows
private theorem box36647_15_gram209_run56_eq : (box36647_15_gram209_run48.bind (run row36647Orientation.signs 8 0x87323270873082a980a9a265a9648764)) = box36647_15_gram209_run56 := by decide +kernel

private theorem box36647_15_gram209_run : box36647_15_gram205_right.bind (run row36647Orientation.signs 64 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a4526452615260525461925142514051954165415021a2654265216581949164615454626152) = box36647_15_gram209_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a4526452615260525461925142514051954165415021a2654265216581949164615454626152 box36647_15_gram209_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a4526452615260525461925142514051954165415021 box36647_15_gram209_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a45264526152 box36647_15_gram209_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a964986485649264 box36647_15_gram209_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a265 box36647_15_gram209_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a1546140614251 box36647_15_gram209_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x87323270873082a980a9a265a96487647654725470547083879274928092a062 box36647_15_gram209_run48_eq (box36647_15_gram209_run56_eq)))))))

def box36647_15_gram209 : Tree 11 := .close 64 0x87323270873082a980a9a265a96487647654725470547083879274928092a062a45264526052984286a15461406142516051405165419041502182a982a5a2654265a165216586a4a96498648564926491648164725461547492a4526452615260525461925142514051954165415021a2654265216581949164615454626152
private theorem box36647_15_gram209_checked : box36647_15_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram205_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram209_run (by decide +kernel)

def box36647_15_gram205 : Tree 11 := .split 6 0x986465424265654242656542 5 6 (72732135869095) box36647_15_gram206 box36647_15_gram209
private theorem box36647_15_gram205_checked : box36647_15_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram204_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram205_run box36647_15_gram205_left_eq box36647_15_gram205_right_eq box36647_15_gram206_checked box36647_15_gram209_checked

private def box36647_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram204_right.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542645192514251502182a5a2654265216595648564916461545462645261526542))).map Grid.toRows)
private def box36647_15_gram210_run0 : Option (Grid 11) := box36647_15_gram210_run0Rows.map Grid.ofRows
private theorem box36647_15_gram210_run0_eq : (box36647_15_gram204_right.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542645192514251502182a5a2654265216595648564916461545462645261526542)) = box36647_15_gram210_run0 := by decide +kernel

private def box36647_15_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram210_run0.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542645192514251502182a5a26542652165))).map Grid.toRows)
private def box36647_15_gram210_run8 : Option (Grid 11) := box36647_15_gram210_run8Rows.map Grid.ofRows
private theorem box36647_15_gram210_run8_eq : (box36647_15_gram210_run0.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542645192514251502182a5a26542652165)) = box36647_15_gram210_run8 := by decide +kernel

private def box36647_15_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram210_run8.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542))).map Grid.toRows)
private def box36647_15_gram210_run16 : Option (Grid 11) := box36647_15_gram210_run16Rows.map Grid.ofRows
private theorem box36647_15_gram210_run16_eq : (box36647_15_gram210_run8.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542)) = box36647_15_gram210_run16 := by decide +kernel

private def box36647_15_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram210_run16.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9426521654065a9649864926491647254))).map Grid.toRows)
private def box36647_15_gram210_run24 : Option (Grid 11) := box36647_15_gram210_run24Rows.map Grid.ofRows
private theorem box36647_15_gram210_run24_eq : (box36647_15_gram210_run16.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9426521654065a9649864926491647254)) = box36647_15_gram210_run24 := by decide +kernel

private def box36647_15_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram210_run24.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9))).map Grid.toRows)
private def box36647_15_gram210_run32 : Option (Grid 11) := box36647_15_gram210_run32Rows.map Grid.ofRows
private theorem box36647_15_gram210_run32_eq : (box36647_15_gram210_run24.bind (run row36647Orientation.signs 8 0x807387928092709298429042405190415021402182a9)) = box36647_15_gram210_run32 := by decide +kernel

private def box36647_15_gram210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram210_run32.bind (run row36647Orientation.signs 3 0x807387928092))).map Grid.toRows)
private def box36647_15_gram210_run40 : Option (Grid 11) := box36647_15_gram210_run40Rows.map Grid.ofRows
private theorem box36647_15_gram210_run40_eq : (box36647_15_gram210_run32.bind (run row36647Orientation.signs 3 0x807387928092)) = box36647_15_gram210_run40 := by decide +kernel

private theorem box36647_15_gram210_run : box36647_15_gram204_right.bind (run row36647Orientation.signs 43 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542645192514251502182a5a2654265216595648564916461545462645261526542) = box36647_15_gram210_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542645192514251502182a5a2654265216595648564916461545462645261526542 box36647_15_gram210_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542645192514251502182a5a26542652165 box36647_15_gram210_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542 box36647_15_gram210_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x807387928092709298429042405190415021402182a9426521654065a9649864926491647254 box36647_15_gram210_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x807387928092709298429042405190415021402182a9 box36647_15_gram210_run32_eq (box36647_15_gram210_run40_eq)))))

def box36647_15_gram210 : Tree 11 := .close 43 0x807387928092709298429042405190415021402182a9426521654065a964986492649164725461547492a462a4526452615260526542645192514251502182a5a2654265216595648564916461545462645261526542
private theorem box36647_15_gram210_checked : box36647_15_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram204_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram210_run (by decide +kernel)

def box36647_15_gram204 : Tree 11 := .split 10 0x9154425121a6a265619495649154615265424251 4 6 (-132781454310587) box36647_15_gram205 box36647_15_gram210
theorem box36647_15_gram204_checked : box36647_15_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram166_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram204_run box36647_15_gram204_left_eq box36647_15_gram204_right_eq box36647_15_gram205_checked box36647_15_gram210_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
