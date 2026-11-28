module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2677_right.bind (run row17503Orientation.signs 5 0x938191a4918393819183))).map Grid.toRows)
private def box17503_15_gram2721_run0 : Option (Grid 11) := box17503_15_gram2721_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2721_run0_eq : (box17503_15_gram2677_right.bind (run row17503Orientation.signs 5 0x938191a4918393819183)) = box17503_15_gram2721_run0 := by decide +kernel

private theorem box17503_15_gram2721_run : box17503_15_gram2677_right.bind (run row17503Orientation.signs 5 0x938191a4918393819183) = box17503_15_gram2721_run0 :=
  box17503_15_gram2721_run0_eq

private def box17503_15_gram2721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2721_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2721_left : Option (Grid 11) := box17503_15_gram2721_leftRows.map Grid.ofRows
private theorem box17503_15_gram2721_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2721_run0 0 0 1 10 (164259653656738) false = box17503_15_gram2721_left := by decide +kernel

private def box17503_15_gram2721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2721_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2721_right : Option (Grid 11) := box17503_15_gram2721_rightRows.map Grid.ofRows
private theorem box17503_15_gram2721_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2721_run0 0 0 1 10 (164259653656738) true = box17503_15_gram2721_right := by decide +kernel

private theorem box17503_15_gram2722_run : box17503_15_gram2721_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2721_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2721_left

private def box17503_15_gram2722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2721_left 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2722_left : Option (Grid 11) := box17503_15_gram2722_leftRows.map Grid.ofRows
private theorem box17503_15_gram2722_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2721_left 0 0 8 10 (-16915968338578) false = box17503_15_gram2722_left := by decide +kernel

private def box17503_15_gram2722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2721_left 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2722_right : Option (Grid 11) := box17503_15_gram2722_rightRows.map Grid.ofRows
private theorem box17503_15_gram2722_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2721_left 0 0 8 10 (-16915968338578) true = box17503_15_gram2722_right := by decide +kernel

private def box17503_15_gram2723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2722_left.bind (run row17503Orientation.signs 6 0x91a451a4918354a1a94195a8))).map Grid.toRows)
private def box17503_15_gram2723_run0 : Option (Grid 11) := box17503_15_gram2723_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2723_run0_eq : (box17503_15_gram2722_left.bind (run row17503Orientation.signs 6 0x91a451a4918354a1a94195a8)) = box17503_15_gram2723_run0 := by decide +kernel

private theorem box17503_15_gram2723_run : box17503_15_gram2722_left.bind (run row17503Orientation.signs 6 0x91a451a4918354a1a94195a8) = box17503_15_gram2723_run0 :=
  box17503_15_gram2723_run0_eq

private def box17503_15_gram2723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2723_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2723_left : Option (Grid 11) := box17503_15_gram2723_leftRows.map Grid.ofRows
private theorem box17503_15_gram2723_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2723_run0 0 0 1 8 (189161105121101) false = box17503_15_gram2723_left := by decide +kernel

private def box17503_15_gram2723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2723_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2723_right : Option (Grid 11) := box17503_15_gram2723_rightRows.map Grid.ofRows
private theorem box17503_15_gram2723_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2723_run0 0 0 1 8 (189161105121101) true = box17503_15_gram2723_right := by decide +kernel

private def box17503_15_gram2724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2723_left.bind (run row17503Orientation.signs 8 0x9183508193a851a4a94354a1438193a851a884a1a381a94190318031))).map Grid.toRows)
private def box17503_15_gram2724_run0 : Option (Grid 11) := box17503_15_gram2724_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2724_run0_eq : (box17503_15_gram2723_left.bind (run row17503Orientation.signs 8 0x9183508193a851a4a94354a1438193a851a884a1a381a94190318031)) = box17503_15_gram2724_run0 := by decide +kernel

private def box17503_15_gram2724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2724_run0.bind (run row17503Orientation.signs 6 0x9183508193a851a4a94354a1))).map Grid.toRows)
private def box17503_15_gram2724_run8 : Option (Grid 11) := box17503_15_gram2724_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2724_run8_eq : (box17503_15_gram2724_run0.bind (run row17503Orientation.signs 6 0x9183508193a851a4a94354a1)) = box17503_15_gram2724_run8 := by decide +kernel

private theorem box17503_15_gram2724_run : box17503_15_gram2723_left.bind (run row17503Orientation.signs 14 0x9183508193a851a4a94354a1438193a851a884a1a381a94190318031) = box17503_15_gram2724_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9183508193a851a4a94354a1438193a851a884a1a381a94190318031 box17503_15_gram2724_run0_eq (box17503_15_gram2724_run8_eq)

private def box17503_15_gram2724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2724_run8 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2724_left : Option (Grid 11) := box17503_15_gram2724_leftRows.map Grid.ofRows
private theorem box17503_15_gram2724_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2724_run8 0 0 1 10 (158120333435148) false = box17503_15_gram2724_left := by decide +kernel

private def box17503_15_gram2724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2724_run8 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2724_right : Option (Grid 11) := box17503_15_gram2724_rightRows.map Grid.ofRows
private theorem box17503_15_gram2724_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2724_run8 0 0 1 10 (158120333435148) true = box17503_15_gram2724_right := by decide +kernel

private def box17503_15_gram2725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2724_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a143815081a2515031215093a853a851a850a851a49184a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2725_run0 : Option (Grid 11) := box17503_15_gram2725_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2725_run0_eq : (box17503_15_gram2724_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a143815081a2515031215093a853a851a850a851a49184a94384a154a140a1a381a081)) = box17503_15_gram2725_run0 := by decide +kernel

private def box17503_15_gram2725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2725_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a143815081a2515031215093a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram2725_run8 : Option (Grid 11) := box17503_15_gram2725_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2725_run8_eq : (box17503_15_gram2725_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a143815081a2515031215093a853a851a850a8)) = box17503_15_gram2725_run8 := by decide +kernel

private def box17503_15_gram2725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2725_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a14381))).map Grid.toRows)
private def box17503_15_gram2725_run16 : Option (Grid 11) := box17503_15_gram2725_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2725_run16_eq : (box17503_15_gram2725_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a14381)) = box17503_15_gram2725_run16 := by decide +kernel

private def box17503_15_gram2725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2725_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a25195412150))).map Grid.toRows)
private def box17503_15_gram2725_run24 : Option (Grid 11) := box17503_15_gram2725_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2725_run24_eq : (box17503_15_gram2725_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a25195412150)) = box17503_15_gram2725_run24 := by decide +kernel

private def box17503_15_gram2725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2725_run24.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052))).map Grid.toRows)
private def box17503_15_gram2725_run32 : Option (Grid 11) := box17503_15_gram2725_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2725_run32_eq : (box17503_15_gram2725_run24.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052)) = box17503_15_gram2725_run32 := by decide +kernel

private def box17503_15_gram2725_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2725_run32.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a84098))).map Grid.toRows)
private def box17503_15_gram2725_run40 : Option (Grid 11) := box17503_15_gram2725_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2725_run40_eq : (box17503_15_gram2725_run32.bind (run row17503Orientation.signs 8 0x90844093905250a140a19541a04184909180913093a890a84098)) = box17503_15_gram2725_run40 := by decide +kernel

private def box17503_15_gram2725_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2725_run40.bind (run row17503Orientation.signs 5 0x90844093905250a140a1))).map Grid.toRows)
private def box17503_15_gram2725_run48 : Option (Grid 11) := box17503_15_gram2725_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2725_run48_eq : (box17503_15_gram2725_run40.bind (run row17503Orientation.signs 5 0x90844093905250a140a1)) = box17503_15_gram2725_run48 := by decide +kernel

private theorem box17503_15_gram2725_run : box17503_15_gram2724_left.bind (run row17503Orientation.signs 53 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a143815081a2515031215093a853a851a850a851a49184a94384a154a140a1a381a081) = box17503_15_gram2725_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a143815081a2515031215093a853a851a850a851a49184a94384a154a140a1a381a081 box17503_15_gram2725_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a143815081a2515031215093a853a851a850a8 box17503_15_gram2725_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a14381 box17503_15_gram2725_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a25195412150 box17503_15_gram2725_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052 box17503_15_gram2725_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x90844093905250a140a19541a04184909180913093a890a84098 box17503_15_gram2725_run40_eq (box17503_15_gram2725_run48_eq))))))

def box17503_15_gram2725 : Tree 11 := .close 53 0x90844093905250a140a19541a04184909180913093a890a840989184a943905243815081849092859052954182a59285918354a1a2519541215093a890a882a551a49183a94354a143815081a2515031215093a853a851a850a851a49184a94384a154a140a1a381a081
private theorem box17503_15_gram2725_checked : box17503_15_gram2725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2724_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2725_run (by decide +kernel)

private def box17503_15_gram2726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2724_right.bind (run row17503Orientation.signs 8 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a15381438150818451435140519541503193a853a851a891a451a454a1a381a081))).map Grid.toRows)
private def box17503_15_gram2726_run0 : Option (Grid 11) := box17503_15_gram2726_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2726_run0_eq : (box17503_15_gram2724_right.bind (run row17503Orientation.signs 8 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a15381438150818451435140519541503193a853a851a891a451a454a1a381a081)) = box17503_15_gram2726_run0 := by decide +kernel

private def box17503_15_gram2726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2726_run0.bind (run row17503Orientation.signs 8 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a153814381508184514351405195415031))).map Grid.toRows)
private def box17503_15_gram2726_run8 : Option (Grid 11) := box17503_15_gram2726_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2726_run8_eq : (box17503_15_gram2726_run0.bind (run row17503Orientation.signs 8 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a153814381508184514351405195415031)) = box17503_15_gram2726_run8 := by decide +kernel

private def box17503_15_gram2726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2726_run8.bind (run row17503Orientation.signs 8 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a1))).map Grid.toRows)
private def box17503_15_gram2726_run16 : Option (Grid 11) := box17503_15_gram2726_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2726_run16_eq : (box17503_15_gram2726_run8.bind (run row17503Orientation.signs 8 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a1)) = box17503_15_gram2726_run16 := by decide +kernel

private def box17503_15_gram2726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2726_run16.bind (run row17503Orientation.signs 8 0x9043905292a1438150814351a25140515031849021509130))).map Grid.toRows)
private def box17503_15_gram2726_run24 : Option (Grid 11) := box17503_15_gram2726_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2726_run24_eq : (box17503_15_gram2726_run16.bind (run row17503Orientation.signs 8 0x9043905292a1438150814351a25140515031849021509130)) = box17503_15_gram2726_run24 := by decide +kernel

private def box17503_15_gram2726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2726_run24.bind (run row17503Orientation.signs 4 0x9043905292a14381))).map Grid.toRows)
private def box17503_15_gram2726_run32 : Option (Grid 11) := box17503_15_gram2726_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2726_run32_eq : (box17503_15_gram2726_run24.bind (run row17503Orientation.signs 4 0x9043905292a14381)) = box17503_15_gram2726_run32 := by decide +kernel

private theorem box17503_15_gram2726_run : box17503_15_gram2724_right.bind (run row17503Orientation.signs 36 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a15381438150818451435140519541503193a853a851a891a451a454a1a381a081) = box17503_15_gram2726_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a15381438150818451435140519541503193a853a851a891a451a454a1a381a081 box17503_15_gram2726_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a153814381508184514351405195415031 box17503_15_gram2726_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a1 box17503_15_gram2726_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9043905292a1438150814351a25140515031849021509130 box17503_15_gram2726_run24_eq (box17503_15_gram2726_run32_eq))))

def box17503_15_gram2726 : Tree 11 := .close 36 0x9043905292a1438150814351a2514051503184902150913093a891a890a851a4a9439543905254a15381438150818451435140519541503193a853a851a891a451a454a1a381a081
private theorem box17503_15_gram2726_checked : box17503_15_gram2726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2724_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2726_run (by decide +kernel)

def box17503_15_gram2724 : Tree 11 := .split 14 0x9183508193a851a4a94354a1438193a851a884a1a381a94190318031 1 10 (158120333435148) box17503_15_gram2725 box17503_15_gram2726
private theorem box17503_15_gram2724_checked : box17503_15_gram2724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2723_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2724_run box17503_15_gram2724_left_eq box17503_15_gram2724_right_eq box17503_15_gram2725_checked box17503_15_gram2726_checked

private def box17503_15_gram2727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2723_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_15_gram2727_run0 : Option (Grid 11) := box17503_15_gram2727_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2727_run0_eq : (box17503_15_gram2723_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_15_gram2727_run0 := by decide +kernel

private theorem box17503_15_gram2727_run : box17503_15_gram2723_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_15_gram2727_run0 :=
  box17503_15_gram2727_run0_eq

def box17503_15_gram2727 : Tree 11 := .close 1 0x8051
private theorem box17503_15_gram2727_checked : box17503_15_gram2727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2723_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2727_run (by decide +kernel)

def box17503_15_gram2723 : Tree 11 := .split 6 0x91a451a4918354a1a94195a8 1 8 (189161105121101) box17503_15_gram2724 box17503_15_gram2727
private theorem box17503_15_gram2723_checked : box17503_15_gram2723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2722_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2723_run box17503_15_gram2723_left_eq box17503_15_gram2723_right_eq box17503_15_gram2724_checked box17503_15_gram2727_checked

private def box17503_15_gram2728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2722_right.bind (run row17503Orientation.signs 8 0xa18551a4a15454a1a18551a454a151a8))).map Grid.toRows)
private def box17503_15_gram2728_run0 : Option (Grid 11) := box17503_15_gram2728_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2728_run0_eq : (box17503_15_gram2722_right.bind (run row17503Orientation.signs 8 0xa18551a4a15454a1a18551a454a151a8)) = box17503_15_gram2728_run0 := by decide +kernel

private theorem box17503_15_gram2728_run : box17503_15_gram2722_right.bind (run row17503Orientation.signs 8 0xa18551a4a15454a1a18551a454a151a8) = box17503_15_gram2728_run0 :=
  box17503_15_gram2728_run0_eq

def box17503_15_gram2728 : Tree 11 := .close 8 0xa18551a4a15454a1a18551a454a151a8
private theorem box17503_15_gram2728_checked : box17503_15_gram2728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2722_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2728_run (by decide +kernel)

def box17503_15_gram2722 : Tree 11 := .split 0 0x0 8 10 (-16915968338578) box17503_15_gram2723 box17503_15_gram2728
private theorem box17503_15_gram2722_checked : box17503_15_gram2722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2721_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2722_run box17503_15_gram2722_left_eq box17503_15_gram2722_right_eq box17503_15_gram2723_checked box17503_15_gram2728_checked

private def box17503_15_gram2729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2721_right.bind (run row17503Orientation.signs 5 0x108551a454a151a851a4))).map Grid.toRows)
private def box17503_15_gram2729_run0 : Option (Grid 11) := box17503_15_gram2729_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2729_run0_eq : (box17503_15_gram2721_right.bind (run row17503Orientation.signs 5 0x108551a454a151a851a4)) = box17503_15_gram2729_run0 := by decide +kernel

private theorem box17503_15_gram2729_run : box17503_15_gram2721_right.bind (run row17503Orientation.signs 5 0x108551a454a151a851a4) = box17503_15_gram2729_run0 :=
  box17503_15_gram2729_run0_eq

def box17503_15_gram2729 : Tree 11 := .close 5 0x108551a454a151a851a4
private theorem box17503_15_gram2729_checked : box17503_15_gram2729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2721_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2729_run (by decide +kernel)

def box17503_15_gram2721 : Tree 11 := .split 5 0x938191a4918393819183 1 10 (164259653656738) box17503_15_gram2722 box17503_15_gram2729
theorem box17503_15_gram2721_checked : box17503_15_gram2721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2677_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2721_run box17503_15_gram2721_left_eq box17503_15_gram2721_right_eq box17503_15_gram2722_checked box17503_15_gram2729_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
