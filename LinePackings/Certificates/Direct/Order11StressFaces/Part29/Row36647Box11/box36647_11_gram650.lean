module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_11_gram650_run : box36647_11_gram649_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram649_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram649_left

private def box36647_11_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram649_left 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram650_left : Option (Grid 11) := box36647_11_gram650_leftRows.map Grid.ofRows
private theorem box36647_11_gram650_left_eq : splitChild? row36647Orientation.signs box36647_11_gram649_left 0 0 4 6 (-174423483979418) false = box36647_11_gram650_left := by decide +kernel

private def box36647_11_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram649_left 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram650_right : Option (Grid 11) := box36647_11_gram650_rightRows.map Grid.ofRows
private theorem box36647_11_gram650_right_eq : splitChild? row36647Orientation.signs box36647_11_gram649_left 0 0 4 6 (-174423483979418) true = box36647_11_gram650_right := by decide +kernel

private def box36647_11_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram650_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_11_gram651_run0 : Option (Grid 11) := box36647_11_gram651_run0Rows.map Grid.ofRows
private theorem box36647_11_gram651_run0_eq : (box36647_11_gram650_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_11_gram651_run0 := by decide +kernel

private theorem box36647_11_gram651_run : box36647_11_gram650_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_11_gram651_run0 :=
  box36647_11_gram651_run0_eq

private def box36647_11_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram651_run0 0 0 4 5 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram651_left : Option (Grid 11) := box36647_11_gram651_leftRows.map Grid.ofRows
private theorem box36647_11_gram651_left_eq : splitChild? row36647Orientation.signs box36647_11_gram651_run0 0 0 4 5 (112041907122222) false = box36647_11_gram651_left := by decide +kernel

private def box36647_11_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram651_run0 0 0 4 5 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram651_right : Option (Grid 11) := box36647_11_gram651_rightRows.map Grid.ofRows
private theorem box36647_11_gram651_right_eq : splitChild? row36647Orientation.signs box36647_11_gram651_run0 0 0 4 5 (112041907122222) true = box36647_11_gram651_right := by decide +kernel

private def box36647_11_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram651_left.bind (run row36647Orientation.signs 8 0x4251216561549072615221a66194a96491549564))).map Grid.toRows)
private def box36647_11_gram652_run0 : Option (Grid 11) := box36647_11_gram652_run0Rows.map Grid.ofRows
private theorem box36647_11_gram652_run0_eq : (box36647_11_gram651_left.bind (run row36647Orientation.signs 8 0x4251216561549072615221a66194a96491549564)) = box36647_11_gram652_run0 := by decide +kernel

private def box36647_11_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram652_run0.bind (run row36647Orientation.signs 2 0x42512165))).map Grid.toRows)
private def box36647_11_gram652_run8 : Option (Grid 11) := box36647_11_gram652_run8Rows.map Grid.ofRows
private theorem box36647_11_gram652_run8_eq : (box36647_11_gram652_run0.bind (run row36647Orientation.signs 2 0x42512165)) = box36647_11_gram652_run8 := by decide +kernel

private theorem box36647_11_gram652_run : box36647_11_gram651_left.bind (run row36647Orientation.signs 10 0x4251216561549072615221a66194a96491549564) = box36647_11_gram652_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x4251216561549072615221a66194a96491549564 box36647_11_gram652_run0_eq (box36647_11_gram652_run8_eq)

private def box36647_11_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram652_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram652_left : Option (Grid 11) := box36647_11_gram652_leftRows.map Grid.ofRows
private theorem box36647_11_gram652_left_eq : splitChild? row36647Orientation.signs box36647_11_gram652_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram652_left := by decide +kernel

private def box36647_11_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram652_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram652_right : Option (Grid 11) := box36647_11_gram652_rightRows.map Grid.ofRows
private theorem box36647_11_gram652_right_eq : splitChild? row36647Orientation.signs box36647_11_gram652_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram652_right := by decide +kernel

private def box36647_11_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram652_left.bind (run row36647Orientation.signs 6 0x98649154a96182a686949564))).map Grid.toRows)
private def box36647_11_gram653_run0 : Option (Grid 11) := box36647_11_gram653_run0Rows.map Grid.ofRows
private theorem box36647_11_gram653_run0_eq : (box36647_11_gram652_left.bind (run row36647Orientation.signs 6 0x98649154a96182a686949564)) = box36647_11_gram653_run0 := by decide +kernel

private theorem box36647_11_gram653_run : box36647_11_gram652_left.bind (run row36647Orientation.signs 6 0x98649154a96182a686949564) = box36647_11_gram653_run0 :=
  box36647_11_gram653_run0_eq

private def box36647_11_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram653_run0 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram653_left : Option (Grid 11) := box36647_11_gram653_leftRows.map Grid.ofRows
private theorem box36647_11_gram653_left_eq : splitChild? row36647Orientation.signs box36647_11_gram653_run0 0 0 5 6 (62136645636465) false = box36647_11_gram653_left := by decide +kernel

private def box36647_11_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram653_run0 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram653_right : Option (Grid 11) := box36647_11_gram653_rightRows.map Grid.ofRows
private theorem box36647_11_gram653_right_eq : splitChild? row36647Orientation.signs box36647_11_gram653_run0 0 0 5 6 (62136645636465) true = box36647_11_gram653_right := by decide +kernel

private def box36647_11_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram653_left.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a49154a06260525042a961405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_11_gram654_run0 : Option (Grid 11) := box36647_11_gram654_run0Rows.map Grid.ofRows
private theorem box36647_11_gram654_run0_eq : (box36647_11_gram653_left.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a49154a06260525042a961405150217495a465a2654265a1652165956461546152)) = box36647_11_gram654_run0 := by decide +kernel

private def box36647_11_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram654_run0.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a49154a06260525042a961405150217495))).map Grid.toRows)
private def box36647_11_gram654_run8 : Option (Grid 11) := box36647_11_gram654_run8Rows.map Grid.ofRows
private theorem box36647_11_gram654_run8_eq : (box36647_11_gram654_run0.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a49154a06260525042a961405150217495)) = box36647_11_gram654_run8 := by decide +kernel

private def box36647_11_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram654_run8.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a4))).map Grid.toRows)
private def box36647_11_gram654_run16 : Option (Grid 11) := box36647_11_gram654_run16Rows.map Grid.ofRows
private theorem box36647_11_gram654_run16_eq : (box36647_11_gram654_run8.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a4)) = box36647_11_gram654_run16 := by decide +kernel

private def box36647_11_gram654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram654_run16.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a6))).map Grid.toRows)
private def box36647_11_gram654_run24 : Option (Grid 11) := box36647_11_gram654_run24Rows.map Grid.ofRows
private theorem box36647_11_gram654_run24_eq : (box36647_11_gram654_run16.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a6)) = box36647_11_gram654_run24 := by decide +kernel

private def box36647_11_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram654_run24.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a084))).map Grid.toRows)
private def box36647_11_gram654_run32 : Option (Grid 11) := box36647_11_gram654_run32Rows.map Grid.ofRows
private theorem box36647_11_gram654_run32_eq : (box36647_11_gram654_run24.bind (run row36647Orientation.signs 8 0x87323240431040a88073a0628742704260a1312080a9a084)) = box36647_11_gram654_run32 := by decide +kernel

private def box36647_11_gram654_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram654_run32.bind (run row36647Orientation.signs 4 0x87323240431040a8))).map Grid.toRows)
private def box36647_11_gram654_run40 : Option (Grid 11) := box36647_11_gram654_run40Rows.map Grid.ofRows
private theorem box36647_11_gram654_run40_eq : (box36647_11_gram654_run32.bind (run row36647Orientation.signs 4 0x87323240431040a8)) = box36647_11_gram654_run40 := by decide +kernel

private theorem box36647_11_gram654_run : box36647_11_gram653_left.bind (run row36647Orientation.signs 44 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a49154a06260525042a961405150217495a465a2654265a1652165956461546152) = box36647_11_gram654_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a49154a06260525042a961405150217495a465a2654265a1652165956461546152 box36647_11_gram654_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a49154a06260525042a961405150217495 box36647_11_gram654_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a4 box36647_11_gram654_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a6 box36647_11_gram654_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x87323240431040a88073a0628742704260a1312080a9a084 box36647_11_gram654_run32_eq (box36647_11_gram654_run40_eq)))))

def box36647_11_gram654 : Tree 11 := .close 44 0x87323240431040a88073a0628742704260a1312080a9a0848073749287427042327082a980a992a698647492704290a1a961405192a686a49154a06260525042a961405150217495a465a2654265a1652165956461546152
private theorem box36647_11_gram654_checked : box36647_11_gram654.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram653_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram654_run (by decide +kernel)

private def box36647_11_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram653_right.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654915471547492605250424051502192a67495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_11_gram655_run0 : Option (Grid 11) := box36647_11_gram655_run0Rows.map Grid.ofRows
private theorem box36647_11_gram655_run0_eq : (box36647_11_gram653_right.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654915471547492605250424051502192a67495a465a26542652165956461546152)) = box36647_11_gram655_run0 := by decide +kernel

private def box36647_11_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram655_run0.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654915471547492605250424051502192a6))).map Grid.toRows)
private def box36647_11_gram655_run8 : Option (Grid 11) := box36647_11_gram655_run8Rows.map Grid.ofRows
private theorem box36647_11_gram655_run8_eq : (box36647_11_gram655_run0.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654915471547492605250424051502192a6)) = box36647_11_gram655_run8 := by decide +kernel

private def box36647_11_gram655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram655_run8.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654))).map Grid.toRows)
private def box36647_11_gram655_run16 : Option (Grid 11) := box36647_11_gram655_run16Rows.map Grid.ofRows
private theorem box36647_11_gram655_run16_eq : (box36647_11_gram655_run8.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654)) = box36647_11_gram655_run16 := by decide +kernel

private def box36647_11_gram655_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram655_run16.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a6))).map Grid.toRows)
private def box36647_11_gram655_run24 : Option (Grid 11) := box36647_11_gram655_run24Rows.map Grid.ofRows
private theorem box36647_11_gram655_run24_eq : (box36647_11_gram655_run16.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a6)) = box36647_11_gram655_run24 := by decide +kernel

private def box36647_11_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram655_run24.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742))).map Grid.toRows)
private def box36647_11_gram655_run32 : Option (Grid 11) := box36647_11_gram655_run32Rows.map Grid.ofRows
private theorem box36647_11_gram655_run32_eq : (box36647_11_gram655_run24.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742)) = box36647_11_gram655_run32 := by decide +kernel

private def box36647_11_gram655_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram655_run32.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a34276913240))).map Grid.toRows)
private def box36647_11_gram655_run40 : Option (Grid 11) := box36647_11_gram655_run40Rows.map Grid.ofRows
private theorem box36647_11_gram655_run40_eq : (box36647_11_gram655_run32.bind (run row36647Orientation.signs 8 0x32103176716563a4a384638432848273438263724372a34276913240)) = box36647_11_gram655_run40 := by decide +kernel

private def box36647_11_gram655_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram655_run40.bind (run row36647Orientation.signs 6 0x32103176716563a4a3846384))).map Grid.toRows)
private def box36647_11_gram655_run48 : Option (Grid 11) := box36647_11_gram655_run48Rows.map Grid.ofRows
private theorem box36647_11_gram655_run48_eq : (box36647_11_gram655_run40.bind (run row36647Orientation.signs 6 0x32103176716563a4a3846384)) = box36647_11_gram655_run48 := by decide +kernel

private theorem box36647_11_gram655_run : box36647_11_gram653_right.bind (run row36647Orientation.signs 54 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654915471547492605250424051502192a67495a465a26542652165956461546152) = box36647_11_gram655_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654915471547492605250424051502192a67495a465a26542652165956461546152 box36647_11_gram655_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654915471547492605250424051502192a6 box36647_11_gram655_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654 box36647_11_gram655_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a6 box36647_11_gram655_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742 box36647_11_gram655_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x32103176716563a4a384638432848273438263724372a34276913240 box36647_11_gram655_run40_eq (box36647_11_gram655_run48_eq))))))

def box36647_11_gram655 : Tree 11 := .close 54 0x32103176716563a4a384638432848273438263724372a3427691324031207165827343824372324043a88742a3613120749263727691327082a992a672a571657065a7917691a96140517654915471547492605250424051502192a67495a465a26542652165956461546152
private theorem box36647_11_gram655_checked : box36647_11_gram655.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram653_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram655_run (by decide +kernel)

def box36647_11_gram653 : Tree 11 := .split 6 0x98649154a96182a686949564 5 6 (62136645636465) box36647_11_gram654 box36647_11_gram655
private theorem box36647_11_gram653_checked : box36647_11_gram653.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram652_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram653_run box36647_11_gram653_left_eq box36647_11_gram653_right_eq box36647_11_gram654_checked box36647_11_gram655_checked

private def box36647_11_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram652_right.bind (run row36647Orientation.signs 6 0x654161545462615265424265))).map Grid.toRows)
private def box36647_11_gram656_run0 : Option (Grid 11) := box36647_11_gram656_run0Rows.map Grid.ofRows
private theorem box36647_11_gram656_run0_eq : (box36647_11_gram652_right.bind (run row36647Orientation.signs 6 0x654161545462615265424265)) = box36647_11_gram656_run0 := by decide +kernel

private theorem box36647_11_gram656_run : box36647_11_gram652_right.bind (run row36647Orientation.signs 6 0x654161545462615265424265) = box36647_11_gram656_run0 :=
  box36647_11_gram656_run0_eq

def box36647_11_gram656 : Tree 11 := .close 6 0x654161545462615265424265
private theorem box36647_11_gram656_checked : box36647_11_gram656.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram652_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram656_run (by decide +kernel)

def box36647_11_gram652 : Tree 11 := .split 10 0x4251216561549072615221a66194a96491549564 4 6 (-186899799350857) box36647_11_gram653 box36647_11_gram656
private theorem box36647_11_gram652_checked : box36647_11_gram652.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram651_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram652_run box36647_11_gram652_left_eq box36647_11_gram652_right_eq box36647_11_gram653_checked box36647_11_gram656_checked

private def box36647_11_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram651_right.bind (run row36647Orientation.signs 3 0x9154a4659564))).map Grid.toRows)
private def box36647_11_gram657_run0 : Option (Grid 11) := box36647_11_gram657_run0Rows.map Grid.ofRows
private theorem box36647_11_gram657_run0_eq : (box36647_11_gram651_right.bind (run row36647Orientation.signs 3 0x9154a4659564)) = box36647_11_gram657_run0 := by decide +kernel

private theorem box36647_11_gram657_run : box36647_11_gram651_right.bind (run row36647Orientation.signs 3 0x9154a4659564) = box36647_11_gram657_run0 :=
  box36647_11_gram657_run0_eq

private def box36647_11_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram657_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram657_left : Option (Grid 11) := box36647_11_gram657_leftRows.map Grid.ofRows
private theorem box36647_11_gram657_left_eq : splitChild? row36647Orientation.signs box36647_11_gram657_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram657_left := by decide +kernel

private def box36647_11_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram657_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram657_right : Option (Grid 11) := box36647_11_gram657_rightRows.map Grid.ofRows
private theorem box36647_11_gram657_right_eq : splitChild? row36647Orientation.signs box36647_11_gram657_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram657_right := by decide +kernel

private def box36647_11_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram657_left.bind (run row36647Orientation.signs 8 0x3120a961615242519051615421545042425121a66184915481a942a6a496a465a964986495648654))).map Grid.toRows)
private def box36647_11_gram658_run0 : Option (Grid 11) := box36647_11_gram658_run0Rows.map Grid.ofRows
private theorem box36647_11_gram658_run0_eq : (box36647_11_gram657_left.bind (run row36647Orientation.signs 8 0x3120a961615242519051615421545042425121a66184915481a942a6a496a465a964986495648654)) = box36647_11_gram658_run0 := by decide +kernel

private def box36647_11_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram658_run0.bind (run row36647Orientation.signs 8 0x3120a961615242519051615421545042425121a661849154))).map Grid.toRows)
private def box36647_11_gram658_run8 : Option (Grid 11) := box36647_11_gram658_run8Rows.map Grid.ofRows
private theorem box36647_11_gram658_run8_eq : (box36647_11_gram658_run0.bind (run row36647Orientation.signs 8 0x3120a961615242519051615421545042425121a661849154)) = box36647_11_gram658_run8 := by decide +kernel

private def box36647_11_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram658_run8.bind (run row36647Orientation.signs 4 0x3120a96161524251))).map Grid.toRows)
private def box36647_11_gram658_run16 : Option (Grid 11) := box36647_11_gram658_run16Rows.map Grid.ofRows
private theorem box36647_11_gram658_run16_eq : (box36647_11_gram658_run8.bind (run row36647Orientation.signs 4 0x3120a96161524251)) = box36647_11_gram658_run16 := by decide +kernel

private theorem box36647_11_gram658_run : box36647_11_gram657_left.bind (run row36647Orientation.signs 20 0x3120a961615242519051615421545042425121a66184915481a942a6a496a465a964986495648654) = box36647_11_gram658_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x3120a961615242519051615421545042425121a66184915481a942a6a496a465a964986495648654 box36647_11_gram658_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x3120a961615242519051615421545042425121a661849154 box36647_11_gram658_run8_eq (box36647_11_gram658_run16_eq))

private def box36647_11_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram658_run16 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram658_left : Option (Grid 11) := box36647_11_gram658_leftRows.map Grid.ofRows
private theorem box36647_11_gram658_left_eq : splitChild? row36647Orientation.signs box36647_11_gram658_run16 0 0 5 6 (62136645636465) false = box36647_11_gram658_left := by decide +kernel

private def box36647_11_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram658_run16 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram658_right : Option (Grid 11) := box36647_11_gram658_rightRows.map Grid.ofRows
private theorem box36647_11_gram658_right_eq : splitChild? row36647Orientation.signs box36647_11_gram658_run16 0 0 5 6 (62136645636465) true = box36647_11_gram658_right := by decide +kernel

private def box36647_11_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram658_left.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042405182a992a67492a0525042a9614051502192a67495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_11_gram659_run0 : Option (Grid 11) := box36647_11_gram659_run0Rows.map Grid.ofRows
private theorem box36647_11_gram659_run0_eq : (box36647_11_gram658_left.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042405182a992a67492a0525042a9614051502192a67495a465a26542652165956461546152)) = box36647_11_gram659_run0 := by decide +kernel

private def box36647_11_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram659_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042405182a992a67492a0525042a9614051502192a6))).map Grid.toRows)
private def box36647_11_gram659_run8 : Option (Grid 11) := box36647_11_gram659_run8Rows.map Grid.ofRows
private theorem box36647_11_gram659_run8_eq : (box36647_11_gram659_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042405182a992a67492a0525042a9614051502192a6)) = box36647_11_gram659_run8 := by decide +kernel

private def box36647_11_gram659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram659_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042405182a9))).map Grid.toRows)
private def box36647_11_gram659_run16 : Option (Grid 11) := box36647_11_gram659_run16Rows.map Grid.ofRows
private theorem box36647_11_gram659_run16_eq : (box36647_11_gram659_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042405182a9)) = box36647_11_gram659_run16 := by decide +kernel

private def box36647_11_gram659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram659_run16.bind (run row36647Orientation.signs 3 0x873232404310))).map Grid.toRows)
private def box36647_11_gram659_run24 : Option (Grid 11) := box36647_11_gram659_run24Rows.map Grid.ofRows
private theorem box36647_11_gram659_run24_eq : (box36647_11_gram659_run16.bind (run row36647Orientation.signs 3 0x873232404310)) = box36647_11_gram659_run24 := by decide +kernel

private theorem box36647_11_gram659_run : box36647_11_gram658_left.bind (run row36647Orientation.signs 27 0x87323240431040a8a08480738742a0427042405182a992a67492a0525042a9614051502192a67495a465a26542652165956461546152) = box36647_11_gram659_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x87323240431040a8a08480738742a0427042405182a992a67492a0525042a9614051502192a67495a465a26542652165956461546152 box36647_11_gram659_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x87323240431040a8a08480738742a0427042405182a992a67492a0525042a9614051502192a6 box36647_11_gram659_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x87323240431040a8a08480738742a0427042405182a9 box36647_11_gram659_run16_eq (box36647_11_gram659_run24_eq)))

def box36647_11_gram659 : Tree 11 := .close 27 0x87323240431040a8a08480738742a0427042405182a992a67492a0525042a9614051502192a67495a465a26542652165956461546152
private theorem box36647_11_gram659_checked : box36647_11_gram659.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram658_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram659_run (by decide +kernel)

private def box36647_11_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram658_right.bind (run row36647Orientation.signs 8 0x92a690a1a96186a99154a06260525042a9615021a465a2654265216598649564865461546152))).map Grid.toRows)
private def box36647_11_gram660_run0 : Option (Grid 11) := box36647_11_gram660_run0Rows.map Grid.ofRows
private theorem box36647_11_gram660_run0_eq : (box36647_11_gram658_right.bind (run row36647Orientation.signs 8 0x92a690a1a96186a99154a06260525042a9615021a465a2654265216598649564865461546152)) = box36647_11_gram660_run0 := by decide +kernel

private def box36647_11_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram660_run0.bind (run row36647Orientation.signs 8 0x92a690a1a96186a99154a06260525042a9615021a465))).map Grid.toRows)
private def box36647_11_gram660_run8 : Option (Grid 11) := box36647_11_gram660_run8Rows.map Grid.ofRows
private theorem box36647_11_gram660_run8_eq : (box36647_11_gram660_run0.bind (run row36647Orientation.signs 8 0x92a690a1a96186a99154a06260525042a9615021a465)) = box36647_11_gram660_run8 := by decide +kernel

private def box36647_11_gram660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram660_run8.bind (run row36647Orientation.signs 3 0x92a690a1a961))).map Grid.toRows)
private def box36647_11_gram660_run16 : Option (Grid 11) := box36647_11_gram660_run16Rows.map Grid.ofRows
private theorem box36647_11_gram660_run16_eq : (box36647_11_gram660_run8.bind (run row36647Orientation.signs 3 0x92a690a1a961)) = box36647_11_gram660_run16 := by decide +kernel

private theorem box36647_11_gram660_run : box36647_11_gram658_right.bind (run row36647Orientation.signs 19 0x92a690a1a96186a99154a06260525042a9615021a465a2654265216598649564865461546152) = box36647_11_gram660_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x92a690a1a96186a99154a06260525042a9615021a465a2654265216598649564865461546152 box36647_11_gram660_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x92a690a1a96186a99154a06260525042a9615021a465 box36647_11_gram660_run8_eq (box36647_11_gram660_run16_eq))

private def box36647_11_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram660_run16 0 0 4 5 (118280064807941) false).map Grid.toRows)
private def box36647_11_gram660_left : Option (Grid 11) := box36647_11_gram660_leftRows.map Grid.ofRows
private theorem box36647_11_gram660_left_eq : splitChild? row36647Orientation.signs box36647_11_gram660_run16 0 0 4 5 (118280064807941) false = box36647_11_gram660_left := by decide +kernel

private def box36647_11_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram660_run16 0 0 4 5 (118280064807941) true).map Grid.toRows)
private def box36647_11_gram660_right : Option (Grid 11) := box36647_11_gram660_rightRows.map Grid.ofRows
private theorem box36647_11_gram660_right_eq : splitChild? row36647Orientation.signs box36647_11_gram660_run16 0 0 4 5 (118280064807941) true = box36647_11_gram660_right := by decide +kernel

private def box36647_11_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram660_left.bind (run row36647Orientation.signs 8 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051502186a982a980a974957195426521659864956482546154a042504242514051))).map Grid.toRows)
private def box36647_11_gram661_run0 : Option (Grid 11) := box36647_11_gram661_run0Rows.map Grid.ofRows
private theorem box36647_11_gram661_run0_eq : (box36647_11_gram660_left.bind (run row36647Orientation.signs 8 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051502186a982a980a974957195426521659864956482546154a042504242514051)) = box36647_11_gram661_run0 := by decide +kernel

private def box36647_11_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram661_run0.bind (run row36647Orientation.signs 8 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051502186a982a980a97495719542652165))).map Grid.toRows)
private def box36647_11_gram661_run8 : Option (Grid 11) := box36647_11_gram661_run8Rows.map Grid.ofRows
private theorem box36647_11_gram661_run8_eq : (box36647_11_gram661_run0.bind (run row36647Orientation.signs 8 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051502186a982a980a97495719542652165)) = box36647_11_gram661_run8 := by decide +kernel

private def box36647_11_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram661_run8.bind (run row36647Orientation.signs 8 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051))).map Grid.toRows)
private def box36647_11_gram661_run16 : Option (Grid 11) := box36647_11_gram661_run16Rows.map Grid.ofRows
private theorem box36647_11_gram661_run16_eq : (box36647_11_gram661_run8.bind (run row36647Orientation.signs 8 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051)) = box36647_11_gram661_run16 := by decide +kernel

private def box36647_11_gram661_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram661_run16.bind (run row36647Orientation.signs 8 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492))).map Grid.toRows)
private def box36647_11_gram661_run24 : Option (Grid 11) := box36647_11_gram661_run24Rows.map Grid.ofRows
private theorem box36647_11_gram661_run24_eq : (box36647_11_gram661_run16.bind (run row36647Orientation.signs 8 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492)) = box36647_11_gram661_run24 := by decide +kernel

private def box36647_11_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram661_run24.bind (run row36647Orientation.signs 8 0x60756084708380736072407287428042704276914051))).map Grid.toRows)
private def box36647_11_gram661_run32 : Option (Grid 11) := box36647_11_gram661_run32Rows.map Grid.ofRows
private theorem box36647_11_gram661_run32_eq : (box36647_11_gram661_run24.bind (run row36647Orientation.signs 8 0x60756084708380736072407287428042704276914051)) = box36647_11_gram661_run32 := by decide +kernel

private def box36647_11_gram661_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram661_run32.bind (run row36647Orientation.signs 3 0x607560847083))).map Grid.toRows)
private def box36647_11_gram661_run40 : Option (Grid 11) := box36647_11_gram661_run40Rows.map Grid.ofRows
private theorem box36647_11_gram661_run40_eq : (box36647_11_gram661_run32.bind (run row36647Orientation.signs 3 0x607560847083)) = box36647_11_gram661_run40 := by decide +kernel

private theorem box36647_11_gram661_run : box36647_11_gram660_left.bind (run row36647Orientation.signs 43 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051502186a982a980a974957195426521659864956482546154a042504242514051) = box36647_11_gram661_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051502186a982a980a974957195426521659864956482546154a042504242514051 box36647_11_gram661_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051502186a982a980a97495719542652165 box36647_11_gram661_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051 box36647_11_gram661_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492 box36647_11_gram661_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x60756084708380736072407287428042704276914051 box36647_11_gram661_run32_eq (box36647_11_gram661_run40_eq)))))

def box36647_11_gram661 : Tree 11 := .close 43 0x6075608470838073607240728742804270427691405186a982a972a571659864915470837492874280425042a7917691a96176514051502186a982a980a974957195426521659864956482546154a042504242514051
private theorem box36647_11_gram661_checked : box36647_11_gram661.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram660_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram661_run (by decide +kernel)

private def box36647_11_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram660_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a972a574925042a7914051502174957195426521659564825491546154))).map Grid.toRows)
private def box36647_11_gram662_run0 : Option (Grid 11) := box36647_11_gram662_run0Rows.map Grid.ofRows
private theorem box36647_11_gram662_run0_eq : (box36647_11_gram660_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a972a574925042a7914051502174957195426521659564825491546154)) = box36647_11_gram662_run0 := by decide +kernel

private def box36647_11_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram662_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a972a574925042a79140515021))).map Grid.toRows)
private def box36647_11_gram662_run8 : Option (Grid 11) := box36647_11_gram662_run8Rows.map Grid.ofRows
private theorem box36647_11_gram662_run8_eq : (box36647_11_gram662_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a972a574925042a79140515021)) = box36647_11_gram662_run8 := by decide +kernel

private def box36647_11_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram662_run8.bind (run row36647Orientation.signs 6 0x40a8a08480738742a0427042))).map Grid.toRows)
private def box36647_11_gram662_run16 : Option (Grid 11) := box36647_11_gram662_run16Rows.map Grid.ofRows
private theorem box36647_11_gram662_run16_eq : (box36647_11_gram662_run8.bind (run row36647Orientation.signs 6 0x40a8a08480738742a0427042)) = box36647_11_gram662_run16 := by decide +kernel

private theorem box36647_11_gram662_run : box36647_11_gram660_right.bind (run row36647Orientation.signs 22 0x40a8a08480738742a0427042405182a972a574925042a7914051502174957195426521659564825491546154) = box36647_11_gram662_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x40a8a08480738742a0427042405182a972a574925042a7914051502174957195426521659564825491546154 box36647_11_gram662_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a08480738742a0427042405182a972a574925042a79140515021 box36647_11_gram662_run8_eq (box36647_11_gram662_run16_eq))

def box36647_11_gram662 : Tree 11 := .close 22 0x40a8a08480738742a0427042405182a972a574925042a7914051502174957195426521659564825491546154
private theorem box36647_11_gram662_checked : box36647_11_gram662.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram660_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram662_run (by decide +kernel)

def box36647_11_gram660 : Tree 11 := .split 19 0x92a690a1a96186a99154a06260525042a9615021a465a2654265216598649564865461546152 4 5 (118280064807941) box36647_11_gram661 box36647_11_gram662
private theorem box36647_11_gram660_checked : box36647_11_gram660.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram658_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram660_run box36647_11_gram660_left_eq box36647_11_gram660_right_eq box36647_11_gram661_checked box36647_11_gram662_checked

def box36647_11_gram658 : Tree 11 := .split 20 0x3120a961615242519051615421545042425121a66184915481a942a6a496a465a964986495648654 5 6 (62136645636465) box36647_11_gram659 box36647_11_gram660
private theorem box36647_11_gram658_checked : box36647_11_gram658.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram657_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram658_run box36647_11_gram658_left_eq box36647_11_gram658_right_eq box36647_11_gram659_checked box36647_11_gram660_checked

private def box36647_11_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram657_right.bind (run row36647Orientation.signs 4 0x425121a661546194))).map Grid.toRows)
private def box36647_11_gram663_run0 : Option (Grid 11) := box36647_11_gram663_run0Rows.map Grid.ofRows
private theorem box36647_11_gram663_run0_eq : (box36647_11_gram657_right.bind (run row36647Orientation.signs 4 0x425121a661546194)) = box36647_11_gram663_run0 := by decide +kernel

private theorem box36647_11_gram663_run : box36647_11_gram657_right.bind (run row36647Orientation.signs 4 0x425121a661546194) = box36647_11_gram663_run0 :=
  box36647_11_gram663_run0_eq

private def box36647_11_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram663_run0 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram663_left : Option (Grid 11) := box36647_11_gram663_leftRows.map Grid.ofRows
private theorem box36647_11_gram663_left_eq : splitChild? row36647Orientation.signs box36647_11_gram663_run0 0 0 5 6 (62136645636465) false = box36647_11_gram663_left := by decide +kernel

private def box36647_11_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram663_run0 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram663_right : Option (Grid 11) := box36647_11_gram663_rightRows.map Grid.ofRows
private theorem box36647_11_gram663_right_eq : splitChild? row36647Orientation.signs box36647_11_gram663_run0 0 0 5 6 (62136645636465) true = box36647_11_gram663_right := by decide +kernel

private def box36647_11_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram663_left.bind (run row36647Orientation.signs 3 0x546265424265))).map Grid.toRows)
private def box36647_11_gram664_run0 : Option (Grid 11) := box36647_11_gram664_run0Rows.map Grid.ofRows
private theorem box36647_11_gram664_run0_eq : (box36647_11_gram663_left.bind (run row36647Orientation.signs 3 0x546265424265)) = box36647_11_gram664_run0 := by decide +kernel

private theorem box36647_11_gram664_run : box36647_11_gram663_left.bind (run row36647Orientation.signs 3 0x546265424265) = box36647_11_gram664_run0 :=
  box36647_11_gram664_run0_eq

def box36647_11_gram664 : Tree 11 := .close 3 0x546265424265
private theorem box36647_11_gram664_checked : box36647_11_gram664.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram663_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram664_run (by decide +kernel)

private def box36647_11_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram663_right.bind (run row36647Orientation.signs 4 0x5164615265424265))).map Grid.toRows)
private def box36647_11_gram665_run0 : Option (Grid 11) := box36647_11_gram665_run0Rows.map Grid.ofRows
private theorem box36647_11_gram665_run0_eq : (box36647_11_gram663_right.bind (run row36647Orientation.signs 4 0x5164615265424265)) = box36647_11_gram665_run0 := by decide +kernel

private theorem box36647_11_gram665_run : box36647_11_gram663_right.bind (run row36647Orientation.signs 4 0x5164615265424265) = box36647_11_gram665_run0 :=
  box36647_11_gram665_run0_eq

def box36647_11_gram665 : Tree 11 := .close 4 0x5164615265424265
private theorem box36647_11_gram665_checked : box36647_11_gram665.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram663_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram665_run (by decide +kernel)

def box36647_11_gram663 : Tree 11 := .split 4 0x425121a661546194 5 6 (62136645636465) box36647_11_gram664 box36647_11_gram665
private theorem box36647_11_gram663_checked : box36647_11_gram663.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram657_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram663_run box36647_11_gram663_left_eq box36647_11_gram663_right_eq box36647_11_gram664_checked box36647_11_gram665_checked

def box36647_11_gram657 : Tree 11 := .split 3 0x9154a4659564 4 6 (-186899799350857) box36647_11_gram658 box36647_11_gram663
private theorem box36647_11_gram657_checked : box36647_11_gram657.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram651_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram657_run box36647_11_gram657_left_eq box36647_11_gram657_right_eq box36647_11_gram658_checked box36647_11_gram663_checked

def box36647_11_gram651 : Tree 11 := .split 1 0xa496 4 5 (112041907122222) box36647_11_gram652 box36647_11_gram657
private theorem box36647_11_gram651_checked : box36647_11_gram651.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram650_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram651_run box36647_11_gram651_left_eq box36647_11_gram651_right_eq box36647_11_gram652_checked box36647_11_gram657_checked

private def box36647_11_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram650_right.bind (run row36647Orientation.signs 8 0x61546152546165416154615221a6619491549564))).map Grid.toRows)
private def box36647_11_gram666_run0 : Option (Grid 11) := box36647_11_gram666_run0Rows.map Grid.ofRows
private theorem box36647_11_gram666_run0_eq : (box36647_11_gram650_right.bind (run row36647Orientation.signs 8 0x61546152546165416154615221a6619491549564)) = box36647_11_gram666_run0 := by decide +kernel

private def box36647_11_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram666_run0.bind (run row36647Orientation.signs 2 0x61546152))).map Grid.toRows)
private def box36647_11_gram666_run8 : Option (Grid 11) := box36647_11_gram666_run8Rows.map Grid.ofRows
private theorem box36647_11_gram666_run8_eq : (box36647_11_gram666_run0.bind (run row36647Orientation.signs 2 0x61546152)) = box36647_11_gram666_run8 := by decide +kernel

private theorem box36647_11_gram666_run : box36647_11_gram650_right.bind (run row36647Orientation.signs 10 0x61546152546165416154615221a6619491549564) = box36647_11_gram666_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x61546152546165416154615221a6619491549564 box36647_11_gram666_run0_eq (box36647_11_gram666_run8_eq)

def box36647_11_gram666 : Tree 11 := .close 10 0x61546152546165416154615221a6619491549564
private theorem box36647_11_gram666_checked : box36647_11_gram666.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram650_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram666_run (by decide +kernel)

def box36647_11_gram650 : Tree 11 := .split 0 0x0 4 6 (-174423483979418) box36647_11_gram651 box36647_11_gram666
theorem box36647_11_gram650_checked : box36647_11_gram650.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram649_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram650_run box36647_11_gram650_left_eq box36647_11_gram650_right_eq box36647_11_gram651_checked box36647_11_gram666_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
