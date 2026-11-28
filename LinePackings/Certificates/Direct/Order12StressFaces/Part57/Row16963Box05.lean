module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16963 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16963_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16963Pattern row16963Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box16963_5_start : Option (Grid 12) := box16963_5_startRows.map Grid.ofRows
private theorem box16963_5_start_eq : (some (angleStart row16963Pattern row16963Cuts (208221114021707, 208590549928640))) = box16963_5_start := by decide +kernel

private def box16963_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_start.bind (run row16963Orientation.signs 6 0xa74240212140a2b55142a042))).map Grid.toRows)
private def box16963_5_gram0_run0 : Option (Grid 12) := box16963_5_gram0_run0Rows.map Grid.ofRows
private theorem box16963_5_gram0_run0_eq : (box16963_5_start.bind (run row16963Orientation.signs 6 0xa74240212140a2b55142a042)) = box16963_5_gram0_run0 := by decide +kernel

private theorem box16963_5_gram0_run : box16963_5_start.bind (run row16963Orientation.signs 6 0xa74240212140a2b55142a042) = box16963_5_gram0_run0 :=
  box16963_5_gram0_run0_eq

private def box16963_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram0_run0 0 0 0 4 (70041860138305) false).map Grid.toRows)
private def box16963_5_gram0_left : Option (Grid 12) := box16963_5_gram0_leftRows.map Grid.ofRows
private theorem box16963_5_gram0_left_eq : splitChild? row16963Orientation.signs box16963_5_gram0_run0 0 0 0 4 (70041860138305) false = box16963_5_gram0_left := by decide +kernel

private def box16963_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram0_run0 0 0 0 4 (70041860138305) true).map Grid.toRows)
private def box16963_5_gram0_right : Option (Grid 12) := box16963_5_gram0_rightRows.map Grid.ofRows
private theorem box16963_5_gram0_right_eq : splitChild? row16963Orientation.signs box16963_5_gram0_run0 0 0 0 4 (70041860138305) true = box16963_5_gram0_right := by decide +kernel

private def box16963_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram0_left.bind (run row16963Orientation.signs 3 0x607270427064))).map Grid.toRows)
private def box16963_5_gram1_run0 : Option (Grid 12) := box16963_5_gram1_run0Rows.map Grid.ofRows
private theorem box16963_5_gram1_run0_eq : (box16963_5_gram0_left.bind (run row16963Orientation.signs 3 0x607270427064)) = box16963_5_gram1_run0 := by decide +kernel

private theorem box16963_5_gram1_run : box16963_5_gram0_left.bind (run row16963Orientation.signs 3 0x607270427064) = box16963_5_gram1_run0 :=
  box16963_5_gram1_run0_eq

private def box16963_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram1_run0 0 0 0 4 (48315010811381) false).map Grid.toRows)
private def box16963_5_gram1_left : Option (Grid 12) := box16963_5_gram1_leftRows.map Grid.ofRows
private theorem box16963_5_gram1_left_eq : splitChild? row16963Orientation.signs box16963_5_gram1_run0 0 0 0 4 (48315010811381) false = box16963_5_gram1_left := by decide +kernel

private def box16963_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram1_run0 0 0 0 4 (48315010811381) true).map Grid.toRows)
private def box16963_5_gram1_right : Option (Grid 12) := box16963_5_gram1_rightRows.map Grid.ofRows
private theorem box16963_5_gram1_right_eq : splitChild? row16963Orientation.signs box16963_5_gram1_run0 0 0 0 4 (48315010811381) true = box16963_5_gram1_right := by decide +kernel

private def box16963_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram1_left.bind (run row16963Orientation.signs 32 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b49054bab086a276b4a58075b0425042b690b490a640654054bab086b4a5b2a5b042b690b49054bab086a2b5b4a5b2a58075b7627542b042a0425042b690b49054baa2b5b4a5b2a554baa2b5b4a5b2a5b042b490b46054a2b642b042a2b5b4a5b2a554a2b0a6a276a2b5b2a5a794a0949460b097a276a79480726072704282719460))).map Grid.toRows)
private def box16963_5_gram2_run0 : Option (Grid 12) := box16963_5_gram2_run0Rows.map Grid.ofRows
private theorem box16963_5_gram2_run0_eq : (box16963_5_gram1_left.bind (run row16963Orientation.signs 32 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b49054bab086a276b4a58075b0425042b690b490a640654054bab086b4a5b2a5b042b690b49054bab086a2b5b4a5b2a58075b7627542b042a0425042b690b49054baa2b5b4a5b2a554baa2b5b4a5b2a5b042b490b46054a2b642b042a2b5b4a5b2a554a2b0a6a276a2b5b2a5a794a0949460b097a276a79480726072704282719460)) = box16963_5_gram2_run0 := by decide +kernel

private def box16963_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram2_run0.bind (run row16963Orientation.signs 32 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b49054bab086a276b4a58075b0425042b690b490a640654054bab086b4a5b2a5b042b690b49054bab086a2b5b4a5b2a58075b7627542b042a0425042b690b49054ba))).map Grid.toRows)
private def box16963_5_gram2_run32 : Option (Grid 12) := box16963_5_gram2_run32Rows.map Grid.ofRows
private theorem box16963_5_gram2_run32_eq : (box16963_5_gram2_run0.bind (run row16963Orientation.signs 32 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b49054bab086a276b4a58075b0425042b690b490a640654054bab086b4a5b2a5b042b690b49054bab086a2b5b4a5b2a58075b7627542b042a0425042b690b49054ba)) = box16963_5_gram2_run32 := by decide +kernel

private def box16963_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram2_run32.bind (run row16963Orientation.signs 28 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b490))).map Grid.toRows)
private def box16963_5_gram2_run64 : Option (Grid 12) := box16963_5_gram2_run64Rows.map Grid.ofRows
private theorem box16963_5_gram2_run64_eq : (box16963_5_gram2_run32.bind (run row16963Orientation.signs 28 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b490)) = box16963_5_gram2_run64 := by decide +kernel

private theorem box16963_5_gram2_run : box16963_5_gram1_left.bind (run row16963Orientation.signs 92 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b49054bab086a276b4a58075b0425042b690b490a640654054bab086b4a5b2a5b042b690b49054bab086a2b5b4a5b2a58075b7627542b042a0425042b690b49054baa2b5b4a5b2a554baa2b5b4a5b2a5b042b490b46054a2b642b042a2b5b4a5b2a554a2b0a6a276a2b5b2a5a794a0949460b097a276a79480726072704282719460) = box16963_5_gram2_run64 :=
  run_from_eq row16963Orientation.signs 32 60 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b49054bab086a276b4a58075b0425042b690b490a640654054bab086b4a5b2a5b042b690b49054bab086a2b5b4a5b2a58075b7627542b042a0425042b690b49054baa2b5b4a5b2a554baa2b5b4a5b2a5b042b490b46054a2b642b042a2b5b4a5b2a554a2b0a6a276a2b5b2a5a794a0949460b097a276a79480726072704282719460 box16963_5_gram2_run0_eq (run_from_eq row16963Orientation.signs 32 28 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b49054bab086a276b4a58075b0425042b690b490a640654054bab086b4a5b2a5b042b690b49054bab086a2b5b4a5b2a58075b7627542b042a0425042b690b49054ba box16963_5_gram2_run32_eq (box16963_5_gram2_run64_eq))

private def box16963_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram2_run64 0 0 0 4 (37451586147919) false).map Grid.toRows)
private def box16963_5_gram2_left : Option (Grid 12) := box16963_5_gram2_leftRows.map Grid.ofRows
private theorem box16963_5_gram2_left_eq : splitChild? row16963Orientation.signs box16963_5_gram2_run64 0 0 0 4 (37451586147919) false = box16963_5_gram2_left := by decide +kernel

private def box16963_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram2_run64 0 0 0 4 (37451586147919) true).map Grid.toRows)
private def box16963_5_gram2_right : Option (Grid 12) := box16963_5_gram2_rightRows.map Grid.ofRows
private theorem box16963_5_gram2_right_eq : splitChild? row16963Orientation.signs box16963_5_gram2_run64 0 0 0 4 (37451586147919) true = box16963_5_gram2_right := by decide +kernel

private def box16963_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram2_left.bind (run row16963Orientation.signs 13 0x70b8b7a5b0a5807550a4a794a0949043a0427042504294604310))).map Grid.toRows)
private def box16963_5_gram3_run0 : Option (Grid 12) := box16963_5_gram3_run0Rows.map Grid.ofRows
private theorem box16963_5_gram3_run0_eq : (box16963_5_gram2_left.bind (run row16963Orientation.signs 13 0x70b8b7a5b0a5807550a4a794a0949043a0427042504294604310)) = box16963_5_gram3_run0 := by decide +kernel

private theorem box16963_5_gram3_run : box16963_5_gram2_left.bind (run row16963Orientation.signs 13 0x70b8b7a5b0a5807550a4a794a0949043a0427042504294604310) = box16963_5_gram3_run0 :=
  box16963_5_gram3_run0_eq

def box16963_5_gram3 : Tree 12 := .close 13 0x70b8b7a5b0a5807550a4a794a0949043a0427042504294604310
private theorem box16963_5_gram3_checked : box16963_5_gram3.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box16963_5_gram3_run (by decide +kernel)

private def box16963_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram2_right.bind (run row16963Orientation.signs 8 0x84528432824182703240214084304310))).map Grid.toRows)
private def box16963_5_gram4_run0 : Option (Grid 12) := box16963_5_gram4_run0Rows.map Grid.ofRows
private theorem box16963_5_gram4_run0_eq : (box16963_5_gram2_right.bind (run row16963Orientation.signs 8 0x84528432824182703240214084304310)) = box16963_5_gram4_run0 := by decide +kernel

private theorem box16963_5_gram4_run : box16963_5_gram2_right.bind (run row16963Orientation.signs 8 0x84528432824182703240214084304310) = box16963_5_gram4_run0 :=
  box16963_5_gram4_run0_eq

def box16963_5_gram4 : Tree 12 := .close 8 0x84528432824182703240214084304310
private theorem box16963_5_gram4_checked : box16963_5_gram4.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box16963_5_gram4_run (by decide +kernel)

def box16963_5_gram2 : Tree 12 := .split 92 0x54bab4a58475a254825475626542b490846054bab086b4a5b042b690b49054bab086b4a5b2a584758075a25475626542b0425042b690b49054bab086a276b4a58075b0425042b690b490a640654054bab086b4a5b2a5b042b690b49054bab086a2b5b4a5b2a58075b7627542b042a0425042b690b49054baa2b5b4a5b2a554baa2b5b4a5b2a5b042b490b46054a2b642b042a2b5b4a5b2a554a2b0a6a276a2b5b2a5a794a0949460b097a276a79480726072704282719460 0 4 (37451586147919) box16963_5_gram3 box16963_5_gram4
private theorem box16963_5_gram2_checked : box16963_5_gram2.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box16963_5_gram2_run box16963_5_gram2_left_eq box16963_5_gram2_right_eq box16963_5_gram3_checked box16963_5_gram4_checked

private def box16963_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram1_right.bind (run row16963Orientation.signs 32 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032b7819460a2b5b4a5b2a554a2b1a2b342a276a2b5b4a5b2a5a794a094a174b193904354a2b762b3429460a2b5b4a5b2a5904354a2a276a2b5b2a5a7949460a276a2b5b2a5a794904353219460a276a2b5b2a5a79490435182843282719460716490436142946053209143904361726072734270425042a3419460324021404310))).map Grid.toRows)
private def box16963_5_gram5_run0 : Option (Grid 12) := box16963_5_gram5_run0Rows.map Grid.ofRows
private theorem box16963_5_gram5_run0_eq : (box16963_5_gram1_right.bind (run row16963Orientation.signs 32 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032b7819460a2b5b4a5b2a554a2b1a2b342a276a2b5b4a5b2a5a794a094a174b193904354a2b762b3429460a2b5b4a5b2a5904354a2a276a2b5b2a5a7949460a276a2b5b2a5a794904353219460a276a2b5b2a5a79490435182843282719460716490436142946053209143904361726072734270425042a3419460324021404310)) = box16963_5_gram5_run0 := by decide +kernel

private def box16963_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram5_run0.bind (run row16963Orientation.signs 32 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032b7819460a2b5b4a5b2a554a2b1a2b342a276a2b5b4a5b2a5a794a094a174b193904354a2b762b3429460a2b5b4a5b2a5904354a2a276a2b5b2a5a7949460a276))).map Grid.toRows)
private def box16963_5_gram5_run32 : Option (Grid 12) := box16963_5_gram5_run32Rows.map Grid.ofRows
private theorem box16963_5_gram5_run32_eq : (box16963_5_gram5_run0.bind (run row16963Orientation.signs 32 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032b7819460a2b5b4a5b2a554a2b1a2b342a276a2b5b4a5b2a5a794a094a174b193904354a2b762b3429460a2b5b4a5b2a5904354a2a276a2b5b2a5a7949460a276)) = box16963_5_gram5_run32 := by decide +kernel

private def box16963_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram5_run32.bind (run row16963Orientation.signs 32 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032))).map Grid.toRows)
private def box16963_5_gram5_run64 : Option (Grid 12) := box16963_5_gram5_run64Rows.map Grid.ofRows
private theorem box16963_5_gram5_run64_eq : (box16963_5_gram5_run32.bind (run row16963Orientation.signs 32 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032)) = box16963_5_gram5_run64 := by decide +kernel

private def box16963_5_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram5_run64.bind (run row16963Orientation.signs 6 0xb387b187a2b5b4a5b2a57385))).map Grid.toRows)
private def box16963_5_gram5_run96 : Option (Grid 12) := box16963_5_gram5_run96Rows.map Grid.ofRows
private theorem box16963_5_gram5_run96_eq : (box16963_5_gram5_run64.bind (run row16963Orientation.signs 6 0xb387b187a2b5b4a5b2a57385)) = box16963_5_gram5_run96 := by decide +kernel

private theorem box16963_5_gram5_run : box16963_5_gram1_right.bind (run row16963Orientation.signs 102 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032b7819460a2b5b4a5b2a554a2b1a2b342a276a2b5b4a5b2a5a794a094a174b193904354a2b762b3429460a2b5b4a5b2a5904354a2a276a2b5b2a5a7949460a276a2b5b2a5a794904353219460a276a2b5b2a5a79490435182843282719460716490436142946053209143904361726072734270425042a3419460324021404310) = box16963_5_gram5_run96 :=
  run_from_eq row16963Orientation.signs 32 70 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032b7819460a2b5b4a5b2a554a2b1a2b342a276a2b5b4a5b2a5a794a094a174b193904354a2b762b3429460a2b5b4a5b2a5904354a2a276a2b5b2a5a7949460a276a2b5b2a5a794904353219460a276a2b5b2a5a79490435182843282719460716490436142946053209143904361726072734270425042a3419460324021404310 box16963_5_gram5_run0_eq (run_from_eq row16963Orientation.signs 32 38 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032b7819460a2b5b4a5b2a554a2b1a2b342a276a2b5b4a5b2a5a794a094a174b193904354a2b762b3429460a2b5b4a5b2a5904354a2a276a2b5b2a5a7949460a276 box16963_5_gram5_run32_eq (run_from_eq row16963Orientation.signs 32 6 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032 box16963_5_gram5_run64_eq (box16963_5_gram5_run96_eq)))

private def box16963_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram5_run96 0 0 0 4 (59178435474843) false).map Grid.toRows)
private def box16963_5_gram5_left : Option (Grid 12) := box16963_5_gram5_leftRows.map Grid.ofRows
private theorem box16963_5_gram5_left_eq : splitChild? row16963Orientation.signs box16963_5_gram5_run96 0 0 0 4 (59178435474843) false = box16963_5_gram5_left := by decide +kernel

private def box16963_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram5_run96 0 0 0 4 (59178435474843) true).map Grid.toRows)
private def box16963_5_gram5_right : Option (Grid 12) := box16963_5_gram5_rightRows.map Grid.ofRows
private theorem box16963_5_gram5_right_eq : splitChild? row16963Orientation.signs box16963_5_gram5_run96 0 0 0 4 (59178435474843) true = box16963_5_gram5_right := by decide +kernel

private def box16963_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram5_left.bind (run row16963Orientation.signs 18 0x21a7a2b5b2a5a7947164b283a243a1b2b182b342a142614282719460a340324021404310))).map Grid.toRows)
private def box16963_5_gram6_run0 : Option (Grid 12) := box16963_5_gram6_run0Rows.map Grid.ofRows
private theorem box16963_5_gram6_run0_eq : (box16963_5_gram5_left.bind (run row16963Orientation.signs 18 0x21a7a2b5b2a5a7947164b283a243a1b2b182b342a142614282719460a340324021404310)) = box16963_5_gram6_run0 := by decide +kernel

private theorem box16963_5_gram6_run : box16963_5_gram5_left.bind (run row16963Orientation.signs 18 0x21a7a2b5b2a5a7947164b283a243a1b2b182b342a142614282719460a340324021404310) = box16963_5_gram6_run0 :=
  box16963_5_gram6_run0_eq

def box16963_5_gram6 : Tree 12 := .close 18 0x21a7a2b5b2a5a7947164b283a243a1b2b182b342a142614282719460a340324021404310
private theorem box16963_5_gram6_checked : box16963_5_gram6.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box16963_5_gram6_run (by decide +kernel)

private def box16963_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram5_right.bind (run row16963Orientation.signs 11 0x31b2b382b182b342813282b1b2818271324021404310))).map Grid.toRows)
private def box16963_5_gram7_run0 : Option (Grid 12) := box16963_5_gram7_run0Rows.map Grid.ofRows
private theorem box16963_5_gram7_run0_eq : (box16963_5_gram5_right.bind (run row16963Orientation.signs 11 0x31b2b382b182b342813282b1b2818271324021404310)) = box16963_5_gram7_run0 := by decide +kernel

private theorem box16963_5_gram7_run : box16963_5_gram5_right.bind (run row16963Orientation.signs 11 0x31b2b382b182b342813282b1b2818271324021404310) = box16963_5_gram7_run0 :=
  box16963_5_gram7_run0_eq

def box16963_5_gram7 : Tree 12 := .close 11 0x31b2b382b182b342813282b1b2818271324021404310
private theorem box16963_5_gram7_checked : box16963_5_gram7.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box16963_5_gram7_run (by decide +kernel)

def box16963_5_gram5 : Tree 12 := .split 102 0xb387b187a2b5b4a5b2a573855342b142b132b78154bab487b387b4a57385b1a2b762b342534254bab487a2b5b4a5b2a5b193904354a2b762b69091409130b0a9a276a2b5b2a5a794b042b032b7819460a2b5b4a5b2a554a2b1a2b342a276a2b5b4a5b2a5a794a094a174b193904354a2b762b3429460a2b5b4a5b2a5904354a2a276a2b5b2a5a7949460a276a2b5b2a5a794904353219460a276a2b5b2a5a79490435182843282719460716490436142946053209143904361726072734270425042a3419460324021404310 0 4 (59178435474843) box16963_5_gram6 box16963_5_gram7
private theorem box16963_5_gram5_checked : box16963_5_gram5.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box16963_5_gram5_run box16963_5_gram5_left_eq box16963_5_gram5_right_eq box16963_5_gram6_checked box16963_5_gram7_checked

def box16963_5_gram1 : Tree 12 := .split 3 0x607270427064 0 4 (48315010811381) box16963_5_gram2 box16963_5_gram5
private theorem box16963_5_gram1_checked : box16963_5_gram1.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box16963_5_gram1_run box16963_5_gram1_left_eq box16963_5_gram1_right_eq box16963_5_gram2_checked box16963_5_gram5_checked

private def box16963_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram0_right.bind (run row16963Orientation.signs 13 0x4021214051877164614240212140706461726042504240212140))).map Grid.toRows)
private def box16963_5_gram8_run0 : Option (Grid 12) := box16963_5_gram8_run0Rows.map Grid.ofRows
private theorem box16963_5_gram8_run0_eq : (box16963_5_gram0_right.bind (run row16963Orientation.signs 13 0x4021214051877164614240212140706461726042504240212140)) = box16963_5_gram8_run0 := by decide +kernel

private theorem box16963_5_gram8_run : box16963_5_gram0_right.bind (run row16963Orientation.signs 13 0x4021214051877164614240212140706461726042504240212140) = box16963_5_gram8_run0 :=
  box16963_5_gram8_run0_eq

private def box16963_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram8_run0 0 0 0 4 (85518227813280) false).map Grid.toRows)
private def box16963_5_gram8_left : Option (Grid 12) := box16963_5_gram8_leftRows.map Grid.ofRows
private theorem box16963_5_gram8_left_eq : splitChild? row16963Orientation.signs box16963_5_gram8_run0 0 0 0 4 (85518227813280) false = box16963_5_gram8_left := by decide +kernel

private def box16963_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_5_gram8_run0 0 0 0 4 (85518227813280) true).map Grid.toRows)
private def box16963_5_gram8_right : Option (Grid 12) := box16963_5_gram8_rightRows.map Grid.ofRows
private theorem box16963_5_gram8_right_eq : splitChild? row16963Orientation.signs box16963_5_gram8_run0 0 0 0 4 (85518227813280) true = box16963_5_gram8_right := by decide +kernel

private def box16963_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram8_left.bind (run row16963Orientation.signs 32 0xb5a4b493b342543254bab4a5b2a53285a2545382543282719460534054bab4a553825082805254328132827153205387716480736072734261427042813282715321324021404310))).map Grid.toRows)
private def box16963_5_gram9_run0 : Option (Grid 12) := box16963_5_gram9_run0Rows.map Grid.ofRows
private theorem box16963_5_gram9_run0_eq : (box16963_5_gram8_left.bind (run row16963Orientation.signs 32 0xb5a4b493b342543254bab4a5b2a53285a2545382543282719460534054bab4a553825082805254328132827153205387716480736072734261427042813282715321324021404310)) = box16963_5_gram9_run0 := by decide +kernel

private def box16963_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram9_run0.bind (run row16963Orientation.signs 4 0xb5a4b493b3425432))).map Grid.toRows)
private def box16963_5_gram9_run32 : Option (Grid 12) := box16963_5_gram9_run32Rows.map Grid.ofRows
private theorem box16963_5_gram9_run32_eq : (box16963_5_gram9_run0.bind (run row16963Orientation.signs 4 0xb5a4b493b3425432)) = box16963_5_gram9_run32 := by decide +kernel

private theorem box16963_5_gram9_run : box16963_5_gram8_left.bind (run row16963Orientation.signs 36 0xb5a4b493b342543254bab4a5b2a53285a2545382543282719460534054bab4a553825082805254328132827153205387716480736072734261427042813282715321324021404310) = box16963_5_gram9_run32 :=
  run_from_eq row16963Orientation.signs 32 4 0xb5a4b493b342543254bab4a5b2a53285a2545382543282719460534054bab4a553825082805254328132827153205387716480736072734261427042813282715321324021404310 box16963_5_gram9_run0_eq (box16963_5_gram9_run32_eq)

def box16963_5_gram9 : Tree 12 := .close 36 0xb5a4b493b342543254bab4a5b2a53285a2545382543282719460534054bab4a553825082805254328132827153205387716480736072734261427042813282715321324021404310
private theorem box16963_5_gram9_checked : box16963_5_gram9.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box16963_5_gram9_run (by decide +kernel)

private def box16963_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_5_gram8_right.bind (run row16963Orientation.signs 28 0x3275758353827342753282713240214053204310321053877385736471646142813282715321402163405340324021405420532043103210))).map Grid.toRows)
private def box16963_5_gram10_run0 : Option (Grid 12) := box16963_5_gram10_run0Rows.map Grid.ofRows
private theorem box16963_5_gram10_run0_eq : (box16963_5_gram8_right.bind (run row16963Orientation.signs 28 0x3275758353827342753282713240214053204310321053877385736471646142813282715321402163405340324021405420532043103210)) = box16963_5_gram10_run0 := by decide +kernel

private theorem box16963_5_gram10_run : box16963_5_gram8_right.bind (run row16963Orientation.signs 28 0x3275758353827342753282713240214053204310321053877385736471646142813282715321402163405340324021405420532043103210) = box16963_5_gram10_run0 :=
  box16963_5_gram10_run0_eq

def box16963_5_gram10 : Tree 12 := .close 28 0x3275758353827342753282713240214053204310321053877385736471646142813282715321402163405340324021405420532043103210
private theorem box16963_5_gram10_checked : box16963_5_gram10.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box16963_5_gram10_run (by decide +kernel)

def box16963_5_gram8 : Tree 12 := .split 13 0x4021214051877164614240212140706461726042504240212140 0 4 (85518227813280) box16963_5_gram9 box16963_5_gram10
private theorem box16963_5_gram8_checked : box16963_5_gram8.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box16963_5_gram8_run box16963_5_gram8_left_eq box16963_5_gram8_right_eq box16963_5_gram9_checked box16963_5_gram10_checked

def box16963_5_gram0 : Tree 12 := .split 6 0xa74240212140a2b55142a042 0 4 (70041860138305) box16963_5_gram1 box16963_5_gram8
private theorem box16963_5_gram0_checked : box16963_5_gram0.checkToFrom row16963Orientation.signs (fun _ => false) box16963_5_start = true :=
  Tree.checkToFrom_split_eq box16963_5_gram0_run box16963_5_gram0_left_eq box16963_5_gram0_right_eq box16963_5_gram1_checked box16963_5_gram8_checked

def box16963_5 : CoherenceTree 12 := .box box16963_5_gram0

theorem box16963_5_checked : box16963_5.withAngles row16963Pattern row16963Orientation.signs row16963Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16963Pattern) (s := row16963Orientation.signs) (cuts := row16963Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box16963_5_gram0)
    box16963_5_start_eq box16963_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
