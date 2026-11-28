module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.Bounds

/-! # Gram checks for row 27924 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27924_12_gram17_run : box27924_12_gram16_left.bind (run row27924Orientation.signs 0 0x0) = box27924_12_gram16_left :=
  run_from_zero row27924Orientation.signs 0 box27924_12_gram16_left

private def box27924_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram16_left 0 0 1 7 (-91356711596220) false).map Grid.toRows)
private def box27924_12_gram17_left : Option (Grid 12) := box27924_12_gram17_leftRows.map Grid.ofRows
private theorem box27924_12_gram17_left_eq : splitChild? row27924Orientation.signs box27924_12_gram16_left 0 0 1 7 (-91356711596220) false = box27924_12_gram17_left := by decide +kernel

private def box27924_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram16_left 0 0 1 7 (-91356711596220) true).map Grid.toRows)
private def box27924_12_gram17_right : Option (Grid 12) := box27924_12_gram17_rightRows.map Grid.ofRows
private theorem box27924_12_gram17_right_eq : splitChild? row27924Orientation.signs box27924_12_gram16_left 0 0 1 7 (-91356711596220) true = box27924_12_gram17_right := by decide +kernel

private def box27924_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram17_left.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_12_gram18_run0 : Option (Grid 12) := box27924_12_gram18_run0Rows.map Grid.ofRows
private theorem box27924_12_gram18_run0_eq : (box27924_12_gram17_left.bind (run row27924Orientation.signs 1 0x5471)) = box27924_12_gram18_run0 := by decide +kernel

private theorem box27924_12_gram18_run : box27924_12_gram17_left.bind (run row27924Orientation.signs 1 0x5471) = box27924_12_gram18_run0 :=
  box27924_12_gram18_run0_eq

private def box27924_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram18_run0 0 0 3 7 (45255275519046) false).map Grid.toRows)
private def box27924_12_gram18_left : Option (Grid 12) := box27924_12_gram18_leftRows.map Grid.ofRows
private theorem box27924_12_gram18_left_eq : splitChild? row27924Orientation.signs box27924_12_gram18_run0 0 0 3 7 (45255275519046) false = box27924_12_gram18_left := by decide +kernel

private def box27924_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram18_run0 0 0 3 7 (45255275519046) true).map Grid.toRows)
private def box27924_12_gram18_right : Option (Grid 12) := box27924_12_gram18_rightRows.map Grid.ofRows
private theorem box27924_12_gram18_right_eq : splitChild? row27924Orientation.signs box27924_12_gram18_run0 0 0 3 7 (45255275519046) true = box27924_12_gram18_right := by decide +kernel

private def box27924_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram18_left.bind (run row27924Orientation.signs 6 0x9287437591b39783b173b753))).map Grid.toRows)
private def box27924_12_gram19_run0 : Option (Grid 12) := box27924_12_gram19_run0Rows.map Grid.ofRows
private theorem box27924_12_gram19_run0_eq : (box27924_12_gram18_left.bind (run row27924Orientation.signs 6 0x9287437591b39783b173b753)) = box27924_12_gram19_run0 := by decide +kernel

private theorem box27924_12_gram19_run : box27924_12_gram18_left.bind (run row27924Orientation.signs 6 0x9287437591b39783b173b753) = box27924_12_gram19_run0 :=
  box27924_12_gram19_run0_eq

private def box27924_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram19_run0 0 0 1 7 (-102151469948180) false).map Grid.toRows)
private def box27924_12_gram19_left : Option (Grid 12) := box27924_12_gram19_leftRows.map Grid.ofRows
private theorem box27924_12_gram19_left_eq : splitChild? row27924Orientation.signs box27924_12_gram19_run0 0 0 1 7 (-102151469948180) false = box27924_12_gram19_left := by decide +kernel

private def box27924_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram19_run0 0 0 1 7 (-102151469948180) true).map Grid.toRows)
private def box27924_12_gram19_right : Option (Grid 12) := box27924_12_gram19_rightRows.map Grid.ofRows
private theorem box27924_12_gram19_right_eq : splitChild? row27924Orientation.signs box27924_12_gram19_run0 0 0 1 7 (-102151469948180) true = box27924_12_gram19_right := by decide +kernel

private def box27924_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram19_left.bind (run row27924Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27924_12_gram20_run0 : Option (Grid 12) := box27924_12_gram20_run0Rows.map Grid.ofRows
private theorem box27924_12_gram20_run0_eq : (box27924_12_gram19_left.bind (run row27924Orientation.signs 3 0x534154714371)) = box27924_12_gram20_run0 := by decide +kernel

private theorem box27924_12_gram20_run : box27924_12_gram19_left.bind (run row27924Orientation.signs 3 0x534154714371) = box27924_12_gram20_run0 :=
  box27924_12_gram20_run0_eq

private def box27924_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram20_run0 0 0 3 7 (35921718501752) false).map Grid.toRows)
private def box27924_12_gram20_left : Option (Grid 12) := box27924_12_gram20_leftRows.map Grid.ofRows
private theorem box27924_12_gram20_left_eq : splitChild? row27924Orientation.signs box27924_12_gram20_run0 0 0 3 7 (35921718501752) false = box27924_12_gram20_left := by decide +kernel

private def box27924_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram20_run0 0 0 3 7 (35921718501752) true).map Grid.toRows)
private def box27924_12_gram20_right : Option (Grid 12) := box27924_12_gram20_rightRows.map Grid.ofRows
private theorem box27924_12_gram20_right_eq : splitChild? row27924Orientation.signs box27924_12_gram20_run0 0 0 3 7 (35921718501752) true = box27924_12_gram20_right := by decide +kernel

private def box27924_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram20_left.bind (run row27924Orientation.signs 32 0xa074a793a753a392a0927092a072a352a53292a1a291a2b6ba84a584b873b273927391732173b753a54140313270b397b475a184978385738473b75343717031))).map Grid.toRows)
private def box27924_12_gram21_run0 : Option (Grid 12) := box27924_12_gram21_run0Rows.map Grid.ofRows
private theorem box27924_12_gram21_run0_eq : (box27924_12_gram20_left.bind (run row27924Orientation.signs 32 0xa074a793a753a392a0927092a072a352a53292a1a291a2b6ba84a584b873b273927391732173b753a54140313270b397b475a184978385738473b75343717031)) = box27924_12_gram21_run0 := by decide +kernel

private theorem box27924_12_gram21_run : box27924_12_gram20_left.bind (run row27924Orientation.signs 32 0xa074a793a753a392a0927092a072a352a53292a1a291a2b6ba84a584b873b273927391732173b753a54140313270b397b475a184978385738473b75343717031) = box27924_12_gram21_run0 :=
  box27924_12_gram21_run0_eq

def box27924_12_gram21 : Tree 12 := .close 32 0xa074a793a753a392a0927092a072a352a53292a1a291a2b6ba84a584b873b273927391732173b753a54140313270b397b475a184978385738473b75343717031
private theorem box27924_12_gram21_checked : box27924_12_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram21_run (by decide +kernel)

private def box27924_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram20_right.bind (run row27924Orientation.signs 19 0x21a8a2b6ba84a184b873b27382732173b753b4538471b4513270b897b39797838173b7537031))).map Grid.toRows)
private def box27924_12_gram22_run0 : Option (Grid 12) := box27924_12_gram22_run0Rows.map Grid.ofRows
private theorem box27924_12_gram22_run0_eq : (box27924_12_gram20_right.bind (run row27924Orientation.signs 19 0x21a8a2b6ba84a184b873b27382732173b753b4538471b4513270b897b39797838173b7537031)) = box27924_12_gram22_run0 := by decide +kernel

private theorem box27924_12_gram22_run : box27924_12_gram20_right.bind (run row27924Orientation.signs 19 0x21a8a2b6ba84a184b873b27382732173b753b4538471b4513270b897b39797838173b7537031) = box27924_12_gram22_run0 :=
  box27924_12_gram22_run0_eq

def box27924_12_gram22 : Tree 12 := .close 19 0x21a8a2b6ba84a184b873b27382732173b753b4538471b4513270b897b39797838173b7537031
private theorem box27924_12_gram22_checked : box27924_12_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram22_run (by decide +kernel)

def box27924_12_gram20 : Tree 12 := .split 3 0x534154714371 3 7 (35921718501752) box27924_12_gram21 box27924_12_gram22
private theorem box27924_12_gram20_checked : box27924_12_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram20_run box27924_12_gram20_left_eq box27924_12_gram20_right_eq box27924_12_gram21_checked box27924_12_gram22_checked

private def box27924_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram19_right.bind (run row27924Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27924_12_gram23_run0 : Option (Grid 12) := box27924_12_gram23_run0Rows.map Grid.ofRows
private theorem box27924_12_gram23_run0_eq : (box27924_12_gram19_right.bind (run row27924Orientation.signs 3 0x534154714371)) = box27924_12_gram23_run0 := by decide +kernel

private theorem box27924_12_gram23_run : box27924_12_gram19_right.bind (run row27924Orientation.signs 3 0x534154714371) = box27924_12_gram23_run0 :=
  box27924_12_gram23_run0_eq

private def box27924_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram23_run0 0 0 3 7 (35921718501752) false).map Grid.toRows)
private def box27924_12_gram23_left : Option (Grid 12) := box27924_12_gram23_leftRows.map Grid.ofRows
private theorem box27924_12_gram23_left_eq : splitChild? row27924Orientation.signs box27924_12_gram23_run0 0 0 3 7 (35921718501752) false = box27924_12_gram23_left := by decide +kernel

private def box27924_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram23_run0 0 0 3 7 (35921718501752) true).map Grid.toRows)
private def box27924_12_gram23_right : Option (Grid 12) := box27924_12_gram23_rightRows.map Grid.ofRows
private theorem box27924_12_gram23_right_eq : splitChild? row27924Orientation.signs box27924_12_gram23_run0 0 0 3 7 (35921718501752) true = box27924_12_gram23_right := by decide +kernel

private def box27924_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram23_left.bind (run row27924Orientation.signs 23 0xa174a793a392a19292a1a2b6ba84b873b273927391732173b7533270b397b475a384a18497838473b75343717031))).map Grid.toRows)
private def box27924_12_gram24_run0 : Option (Grid 12) := box27924_12_gram24_run0Rows.map Grid.ofRows
private theorem box27924_12_gram24_run0_eq : (box27924_12_gram23_left.bind (run row27924Orientation.signs 23 0xa174a793a392a19292a1a2b6ba84b873b273927391732173b7533270b397b475a384a18497838473b75343717031)) = box27924_12_gram24_run0 := by decide +kernel

private theorem box27924_12_gram24_run : box27924_12_gram23_left.bind (run row27924Orientation.signs 23 0xa174a793a392a19292a1a2b6ba84b873b273927391732173b7533270b397b475a384a18497838473b75343717031) = box27924_12_gram24_run0 :=
  box27924_12_gram24_run0_eq

def box27924_12_gram24 : Tree 12 := .close 23 0xa174a793a392a19292a1a2b6ba84b873b273927391732173b7533270b397b475a384a18497838473b75343717031
private theorem box27924_12_gram24_checked : box27924_12_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram24_run (by decide +kernel)

private def box27924_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram23_right.bind (run row27924Orientation.signs 21 0x21a8a2b6ba84a184b873b27382732173b753b4538471b45153413270b897b39797838173b75343717031))).map Grid.toRows)
private def box27924_12_gram25_run0 : Option (Grid 12) := box27924_12_gram25_run0Rows.map Grid.ofRows
private theorem box27924_12_gram25_run0_eq : (box27924_12_gram23_right.bind (run row27924Orientation.signs 21 0x21a8a2b6ba84a184b873b27382732173b753b4538471b45153413270b897b39797838173b75343717031)) = box27924_12_gram25_run0 := by decide +kernel

private theorem box27924_12_gram25_run : box27924_12_gram23_right.bind (run row27924Orientation.signs 21 0x21a8a2b6ba84a184b873b27382732173b753b4538471b45153413270b897b39797838173b75343717031) = box27924_12_gram25_run0 :=
  box27924_12_gram25_run0_eq

def box27924_12_gram25 : Tree 12 := .close 21 0x21a8a2b6ba84a184b873b27382732173b753b4538471b45153413270b897b39797838173b75343717031
private theorem box27924_12_gram25_checked : box27924_12_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram25_run (by decide +kernel)

def box27924_12_gram23 : Tree 12 := .split 3 0x534154714371 3 7 (35921718501752) box27924_12_gram24 box27924_12_gram25
private theorem box27924_12_gram23_checked : box27924_12_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram23_run box27924_12_gram23_left_eq box27924_12_gram23_right_eq box27924_12_gram24_checked box27924_12_gram25_checked

def box27924_12_gram19 : Tree 12 := .split 6 0x9287437591b39783b173b753 1 7 (-102151469948180) box27924_12_gram20 box27924_12_gram23
private theorem box27924_12_gram19_checked : box27924_12_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram19_run box27924_12_gram19_left_eq box27924_12_gram19_right_eq box27924_12_gram20_checked box27924_12_gram23_checked

private def box27924_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram18_right.bind (run row27924Orientation.signs 16 0xb89785979573b7535341a0414031923090734371437591759783537132717031))).map Grid.toRows)
private def box27924_12_gram26_run0 : Option (Grid 12) := box27924_12_gram26_run0Rows.map Grid.ofRows
private theorem box27924_12_gram26_run0_eq : (box27924_12_gram18_right.bind (run row27924Orientation.signs 16 0xb89785979573b7535341a0414031923090734371437591759783537132717031)) = box27924_12_gram26_run0 := by decide +kernel

private theorem box27924_12_gram26_run : box27924_12_gram18_right.bind (run row27924Orientation.signs 16 0xb89785979573b7535341a0414031923090734371437591759783537132717031) = box27924_12_gram26_run0 :=
  box27924_12_gram26_run0_eq

private def box27924_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram26_run0 0 0 1 7 (-102151469948180) false).map Grid.toRows)
private def box27924_12_gram26_left : Option (Grid 12) := box27924_12_gram26_leftRows.map Grid.ofRows
private theorem box27924_12_gram26_left_eq : splitChild? row27924Orientation.signs box27924_12_gram26_run0 0 0 1 7 (-102151469948180) false = box27924_12_gram26_left := by decide +kernel

private def box27924_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram26_run0 0 0 1 7 (-102151469948180) true).map Grid.toRows)
private def box27924_12_gram26_right : Option (Grid 12) := box27924_12_gram26_rightRows.map Grid.ofRows
private theorem box27924_12_gram26_right_eq : splitChild? row27924Orientation.signs box27924_12_gram26_run0 0 0 1 7 (-102151469948180) true = box27924_12_gram26_right := by decide +kernel

private def box27924_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram26_left.bind (run row27924Orientation.signs 32 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475b175b26565b3b87396739273b7537653b253ba43a56263526152a281b451b3975287b475b17565b38273b753865363523210b397528765b38273b75365b26352a541213063203210b3975287a1848273b753b253605221303210b39752878175a08485735073b753534140312130917390738073857154714371827132717031))).map Grid.toRows)
private def box27924_12_gram27_run0 : Option (Grid 12) := box27924_12_gram27_run0Rows.map Grid.ofRows
private theorem box27924_12_gram27_run0_eq : (box27924_12_gram26_left.bind (run row27924Orientation.signs 32 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475b175b26565b3b87396739273b7537653b253ba43a56263526152a281b451b3975287b475b17565b38273b753865363523210b397528765b38273b75365b26352a541213063203210b3975287a1848273b753b253605221303210b39752878175a08485735073b753534140312130917390738073857154714371827132717031)) = box27924_12_gram27_run0 := by decide +kernel

private def box27924_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram27_run0.bind (run row27924Orientation.signs 32 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475b175b26565b3b87396739273b7537653b253ba43a56263526152a281b451b3975287b475b17565b38273b753865363523210b397528765b38273b75365b26352))).map Grid.toRows)
private def box27924_12_gram27_run32 : Option (Grid 12) := box27924_12_gram27_run32Rows.map Grid.ofRows
private theorem box27924_12_gram27_run32_eq : (box27924_12_gram27_run0.bind (run row27924Orientation.signs 32 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475b175b26565b3b87396739273b7537653b253ba43a56263526152a281b451b3975287b475b17565b38273b753865363523210b397528765b38273b75365b26352)) = box27924_12_gram27_run32 := by decide +kernel

private def box27924_12_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram27_run32.bind (run row27924Orientation.signs 32 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475))).map Grid.toRows)
private def box27924_12_gram27_run64 : Option (Grid 12) := box27924_12_gram27_run64Rows.map Grid.ofRows
private theorem box27924_12_gram27_run64_eq : (box27924_12_gram27_run32.bind (run row27924Orientation.signs 32 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475)) = box27924_12_gram27_run64 := by decide +kernel

private def box27924_12_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram27_run64.bind (run row27924Orientation.signs 14 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152))).map Grid.toRows)
private def box27924_12_gram27_run96 : Option (Grid 12) := box27924_12_gram27_run96Rows.map Grid.ofRows
private theorem box27924_12_gram27_run96_eq : (box27924_12_gram27_run64.bind (run row27924Orientation.signs 14 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152)) = box27924_12_gram27_run96 := by decide +kernel

private theorem box27924_12_gram27_run : box27924_12_gram26_left.bind (run row27924Orientation.signs 110 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475b175b26565b3b87396739273b7537653b253ba43a56263526152a281b451b3975287b475b17565b38273b753865363523210b397528765b38273b75365b26352a541213063203210b3975287a1848273b753b253605221303210b39752878175a08485735073b753534140312130917390738073857154714371827132717031) = box27924_12_gram27_run96 :=
  run_from_eq row27924Orientation.signs 32 78 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475b175b26565b3b87396739273b7537653b253ba43a56263526152a281b451b3975287b475b17565b38273b753865363523210b397528765b38273b75365b26352a541213063203210b3975287a1848273b753b253605221303210b39752878175a08485735073b753534140312130917390738073857154714371827132717031 box27924_12_gram27_run0_eq (run_from_eq row27924Orientation.signs 32 46 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475b175b26565b3b87396739273b7537653b253ba43a56263526152a281b451b3975287b475b17565b38273b753865363523210b397528765b38273b75365b26352 box27924_12_gram27_run32_eq (run_from_eq row27924Orientation.signs 32 14 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475 box27924_12_gram27_run64_eq (box27924_12_gram27_run96_eq)))

def box27924_12_gram27 : Tree 12 := .close 110 0x21a992a6a18686a5a265a584a17465b3a7939273a562a35263526152a29186212190a540321086b961a8b397a2b692b6b26565b3b753b253ba43a562a0629652a352635261526052a291b45186215021219086b9b397a2b692b6b475b175b26565b3b87396739273b7537653b253ba43a56263526152a281b451b3975287b475b17565b38273b753865363523210b397528765b38273b75365b26352a541213063203210b3975287a1848273b753b253605221303210b39752878175a08485735073b753534140312130917390738073857154714371827132717031
private theorem box27924_12_gram27_checked : box27924_12_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram27_run (by decide +kernel)

private def box27924_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram26_right.bind (run row27924Orientation.signs 30 0xb397b475b753b397b753b397a584a574b753a791ba90b397b097a384a184a084b073b753847153414031857391738173907380738571547143717031))).map Grid.toRows)
private def box27924_12_gram28_run0 : Option (Grid 12) := box27924_12_gram28_run0Rows.map Grid.ofRows
private theorem box27924_12_gram28_run0_eq : (box27924_12_gram26_right.bind (run row27924Orientation.signs 30 0xb397b475b753b397b753b397a584a574b753a791ba90b397b097a384a184a084b073b753847153414031857391738173907380738571547143717031)) = box27924_12_gram28_run0 := by decide +kernel

private theorem box27924_12_gram28_run : box27924_12_gram26_right.bind (run row27924Orientation.signs 30 0xb397b475b753b397b753b397a584a574b753a791ba90b397b097a384a184a084b073b753847153414031857391738173907380738571547143717031) = box27924_12_gram28_run0 :=
  box27924_12_gram28_run0_eq

private def box27924_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram28_run0 0 0 3 7 (54588832536340) false).map Grid.toRows)
private def box27924_12_gram28_left : Option (Grid 12) := box27924_12_gram28_leftRows.map Grid.ofRows
private theorem box27924_12_gram28_left_eq : splitChild? row27924Orientation.signs box27924_12_gram28_run0 0 0 3 7 (54588832536340) false = box27924_12_gram28_left := by decide +kernel

private def box27924_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram28_run0 0 0 3 7 (54588832536340) true).map Grid.toRows)
private def box27924_12_gram28_right : Option (Grid 12) := box27924_12_gram28_rightRows.map Grid.ofRows
private theorem box27924_12_gram28_right_eq : splitChild? row27924Orientation.signs box27924_12_gram28_run0 0 0 3 7 (54588832536340) true = box27924_12_gram28_right := by decide +kernel

private def box27924_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram28_left.bind (run row27924Orientation.signs 17 0x92a1a2912190921021a9a2b6ba84a184b873b2739273917381739073ba53b7533270))).map Grid.toRows)
private def box27924_12_gram29_run0 : Option (Grid 12) := box27924_12_gram29_run0Rows.map Grid.ofRows
private theorem box27924_12_gram29_run0_eq : (box27924_12_gram28_left.bind (run row27924Orientation.signs 17 0x92a1a2912190921021a9a2b6ba84a184b873b2739273917381739073ba53b7533270)) = box27924_12_gram29_run0 := by decide +kernel

private theorem box27924_12_gram29_run : box27924_12_gram28_left.bind (run row27924Orientation.signs 17 0x92a1a2912190921021a9a2b6ba84a184b873b2739273917381739073ba53b7533270) = box27924_12_gram29_run0 :=
  box27924_12_gram29_run0_eq

def box27924_12_gram29 : Tree 12 := .close 17 0x92a1a2912190921021a9a2b6ba84a184b873b2739273917381739073ba53b7533270
private theorem box27924_12_gram29_checked : box27924_12_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram29_run (by decide +kernel)

private def box27924_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram28_right.bind (run row27924Orientation.signs 22 0x32b7b397b2a6ba84b873b753a2818471534132702130b397b475a184978382738173b7534371327170313270))).map Grid.toRows)
private def box27924_12_gram30_run0 : Option (Grid 12) := box27924_12_gram30_run0Rows.map Grid.ofRows
private theorem box27924_12_gram30_run0_eq : (box27924_12_gram28_right.bind (run row27924Orientation.signs 22 0x32b7b397b2a6ba84b873b753a2818471534132702130b397b475a184978382738173b7534371327170313270)) = box27924_12_gram30_run0 := by decide +kernel

private theorem box27924_12_gram30_run : box27924_12_gram28_right.bind (run row27924Orientation.signs 22 0x32b7b397b2a6ba84b873b753a2818471534132702130b397b475a184978382738173b7534371327170313270) = box27924_12_gram30_run0 :=
  box27924_12_gram30_run0_eq

def box27924_12_gram30 : Tree 12 := .close 22 0x32b7b397b2a6ba84b873b753a2818471534132702130b397b475a184978382738173b7534371327170313270
private theorem box27924_12_gram30_checked : box27924_12_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram30_run (by decide +kernel)

def box27924_12_gram28 : Tree 12 := .split 30 0xb397b475b753b397b753b397a584a574b753a791ba90b397b097a384a184a084b073b753847153414031857391738173907380738571547143717031 3 7 (54588832536340) box27924_12_gram29 box27924_12_gram30
private theorem box27924_12_gram28_checked : box27924_12_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram28_run box27924_12_gram28_left_eq box27924_12_gram28_right_eq box27924_12_gram29_checked box27924_12_gram30_checked

def box27924_12_gram26 : Tree 12 := .split 16 0xb89785979573b7535341a0414031923090734371437591759783537132717031 1 7 (-102151469948180) box27924_12_gram27 box27924_12_gram28
private theorem box27924_12_gram26_checked : box27924_12_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram26_run box27924_12_gram26_left_eq box27924_12_gram26_right_eq box27924_12_gram27_checked box27924_12_gram28_checked

def box27924_12_gram18 : Tree 12 := .split 1 0x5471 3 7 (45255275519046) box27924_12_gram19 box27924_12_gram26
private theorem box27924_12_gram18_checked : box27924_12_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram18_run box27924_12_gram18_left_eq box27924_12_gram18_right_eq box27924_12_gram19_checked box27924_12_gram26_checked

private def box27924_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram17_right.bind (run row27924Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27924_12_gram31_run0 : Option (Grid 12) := box27924_12_gram31_run0Rows.map Grid.ofRows
private theorem box27924_12_gram31_run0_eq : (box27924_12_gram17_right.bind (run row27924Orientation.signs 2 0x43755471)) = box27924_12_gram31_run0 := by decide +kernel

private theorem box27924_12_gram31_run : box27924_12_gram17_right.bind (run row27924Orientation.signs 2 0x43755471) = box27924_12_gram31_run0 :=
  box27924_12_gram31_run0_eq

private def box27924_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram31_run0 0 0 3 7 (45255275519046) false).map Grid.toRows)
private def box27924_12_gram31_left : Option (Grid 12) := box27924_12_gram31_leftRows.map Grid.ofRows
private theorem box27924_12_gram31_left_eq : splitChild? row27924Orientation.signs box27924_12_gram31_run0 0 0 3 7 (45255275519046) false = box27924_12_gram31_left := by decide +kernel

private def box27924_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram31_run0 0 0 3 7 (45255275519046) true).map Grid.toRows)
private def box27924_12_gram31_right : Option (Grid 12) := box27924_12_gram31_rightRows.map Grid.ofRows
private theorem box27924_12_gram31_right_eq : splitChild? row27924Orientation.signs box27924_12_gram31_run0 0 0 3 7 (45255275519046) true = box27924_12_gram31_right := by decide +kernel

private def box27924_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram31_left.bind (run row27924Orientation.signs 7 0x9230327091b39783b173b7537031))).map Grid.toRows)
private def box27924_12_gram32_run0 : Option (Grid 12) := box27924_12_gram32_run0Rows.map Grid.ofRows
private theorem box27924_12_gram32_run0_eq : (box27924_12_gram31_left.bind (run row27924Orientation.signs 7 0x9230327091b39783b173b7537031)) = box27924_12_gram32_run0 := by decide +kernel

private theorem box27924_12_gram32_run : box27924_12_gram31_left.bind (run row27924Orientation.signs 7 0x9230327091b39783b173b7537031) = box27924_12_gram32_run0 :=
  box27924_12_gram32_run0_eq

private def box27924_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram32_run0 0 0 1 7 (-80561953244260) false).map Grid.toRows)
private def box27924_12_gram32_left : Option (Grid 12) := box27924_12_gram32_leftRows.map Grid.ofRows
private theorem box27924_12_gram32_left_eq : splitChild? row27924Orientation.signs box27924_12_gram32_run0 0 0 1 7 (-80561953244260) false = box27924_12_gram32_left := by decide +kernel

private def box27924_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram32_run0 0 0 1 7 (-80561953244260) true).map Grid.toRows)
private def box27924_12_gram32_right : Option (Grid 12) := box27924_12_gram32_rightRows.map Grid.ofRows
private theorem box27924_12_gram32_right_eq : splitChild? row27924Orientation.signs box27924_12_gram32_run0 0 0 1 7 (-80561953244260) true = box27924_12_gram32_right := by decide +kernel

private def box27924_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram32_left.bind (run row27924Orientation.signs 14 0x9781917397815341a0414031b4759173b753a7815471537143717031))).map Grid.toRows)
private def box27924_12_gram33_run0 : Option (Grid 12) := box27924_12_gram33_run0Rows.map Grid.ofRows
private theorem box27924_12_gram33_run0_eq : (box27924_12_gram32_left.bind (run row27924Orientation.signs 14 0x9781917397815341a0414031b4759173b753a7815471537143717031)) = box27924_12_gram33_run0 := by decide +kernel

private theorem box27924_12_gram33_run : box27924_12_gram32_left.bind (run row27924Orientation.signs 14 0x9781917397815341a0414031b4759173b753a7815471537143717031) = box27924_12_gram33_run0 :=
  box27924_12_gram33_run0_eq

private def box27924_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram33_run0 0 0 3 7 (35921718501752) false).map Grid.toRows)
private def box27924_12_gram33_left : Option (Grid 12) := box27924_12_gram33_leftRows.map Grid.ofRows
private theorem box27924_12_gram33_left_eq : splitChild? row27924Orientation.signs box27924_12_gram33_run0 0 0 3 7 (35921718501752) false = box27924_12_gram33_left := by decide +kernel

private def box27924_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram33_run0 0 0 3 7 (35921718501752) true).map Grid.toRows)
private def box27924_12_gram33_right : Option (Grid 12) := box27924_12_gram33_rightRows.map Grid.ofRows
private theorem box27924_12_gram33_right_eq : splitChild? row27924Orientation.signs box27924_12_gram33_run0 0 0 3 7 (35921718501752) true = box27924_12_gram33_right := by decide +kernel

private def box27924_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram33_left.bind (run row27924Orientation.signs 32 0x32b7b397b2a6ba53b753a253a592a392a35292a1a29195412190a520b397a2b6ba84a584b873b273927352739173b753a253a052a291a09197818571847150419431403192703270b397a2b6b475ba84a584a184a084a574a79397839083b87385738473b273527391738173217380735073b753437170313270))).map Grid.toRows)
private def box27924_12_gram34_run0 : Option (Grid 12) := box27924_12_gram34_run0Rows.map Grid.ofRows
private theorem box27924_12_gram34_run0_eq : (box27924_12_gram33_left.bind (run row27924Orientation.signs 32 0x32b7b397b2a6ba53b753a253a592a392a35292a1a29195412190a520b397a2b6ba84a584b873b273927352739173b753a253a052a291a09197818571847150419431403192703270b397a2b6b475ba84a584a184a084a574a79397839083b87385738473b273527391738173217380735073b753437170313270)) = box27924_12_gram34_run0 := by decide +kernel

private def box27924_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram34_run0.bind (run row27924Orientation.signs 29 0x32b7b397b2a6ba53b753a253a592a392a35292a1a29195412190a520b397a2b6ba84a584b873b273927352739173b753a253a052a291a0919781))).map Grid.toRows)
private def box27924_12_gram34_run32 : Option (Grid 12) := box27924_12_gram34_run32Rows.map Grid.ofRows
private theorem box27924_12_gram34_run32_eq : (box27924_12_gram34_run0.bind (run row27924Orientation.signs 29 0x32b7b397b2a6ba53b753a253a592a392a35292a1a29195412190a520b397a2b6ba84a584b873b273927352739173b753a253a052a291a0919781)) = box27924_12_gram34_run32 := by decide +kernel

private theorem box27924_12_gram34_run : box27924_12_gram33_left.bind (run row27924Orientation.signs 61 0x32b7b397b2a6ba53b753a253a592a392a35292a1a29195412190a520b397a2b6ba84a584b873b273927352739173b753a253a052a291a09197818571847150419431403192703270b397a2b6b475ba84a584a184a084a574a79397839083b87385738473b273527391738173217380735073b753437170313270) = box27924_12_gram34_run32 :=
  run_from_eq row27924Orientation.signs 32 29 0x32b7b397b2a6ba53b753a253a592a392a35292a1a29195412190a520b397a2b6ba84a584b873b273927352739173b753a253a052a291a09197818571847150419431403192703270b397a2b6b475ba84a584a184a084a574a79397839083b87385738473b273527391738173217380735073b753437170313270 box27924_12_gram34_run0_eq (box27924_12_gram34_run32_eq)

def box27924_12_gram34 : Tree 12 := .close 61 0x32b7b397b2a6ba53b753a253a592a392a35292a1a29195412190a520b397a2b6ba84a584b873b273927352739173b753a253a052a291a09197818571847150419431403192703270b397a2b6b475ba84a584a184a084a574a79397839083b87385738473b273527391738173217380735073b753437170313270
private theorem box27924_12_gram34_checked : box27924_12_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram34_run (by decide +kernel)

private def box27924_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram33_right.bind (run row27924Orientation.signs 32 0x7320321021a9a2b6ba84a184b873b273927391732173b753a2918471b451534192703270b897b397b197b475b175a184978390839173817321738073b7535371437170313270))).map Grid.toRows)
private def box27924_12_gram35_run0 : Option (Grid 12) := box27924_12_gram35_run0Rows.map Grid.ofRows
private theorem box27924_12_gram35_run0_eq : (box27924_12_gram33_right.bind (run row27924Orientation.signs 32 0x7320321021a9a2b6ba84a184b873b273927391732173b753a2918471b451534192703270b897b397b197b475b175a184978390839173817321738073b7535371437170313270)) = box27924_12_gram35_run0 := by decide +kernel

private def box27924_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram35_run0.bind (run row27924Orientation.signs 3 0x7320321021a9))).map Grid.toRows)
private def box27924_12_gram35_run32 : Option (Grid 12) := box27924_12_gram35_run32Rows.map Grid.ofRows
private theorem box27924_12_gram35_run32_eq : (box27924_12_gram35_run0.bind (run row27924Orientation.signs 3 0x7320321021a9)) = box27924_12_gram35_run32 := by decide +kernel

private theorem box27924_12_gram35_run : box27924_12_gram33_right.bind (run row27924Orientation.signs 35 0x7320321021a9a2b6ba84a184b873b273927391732173b753a2918471b451534192703270b897b397b197b475b175a184978390839173817321738073b7535371437170313270) = box27924_12_gram35_run32 :=
  run_from_eq row27924Orientation.signs 32 3 0x7320321021a9a2b6ba84a184b873b273927391732173b753a2918471b451534192703270b897b397b197b475b175a184978390839173817321738073b7535371437170313270 box27924_12_gram35_run0_eq (box27924_12_gram35_run32_eq)

def box27924_12_gram35 : Tree 12 := .close 35 0x7320321021a9a2b6ba84a184b873b273927391732173b753a2918471b451534192703270b897b397b197b475b175a184978390839173817321738073b7535371437170313270
private theorem box27924_12_gram35_checked : box27924_12_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram35_run (by decide +kernel)

def box27924_12_gram33 : Tree 12 := .split 14 0x9781917397815341a0414031b4759173b753a7815471537143717031 3 7 (35921718501752) box27924_12_gram34 box27924_12_gram35
private theorem box27924_12_gram33_checked : box27924_12_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram33_run box27924_12_gram33_left_eq box27924_12_gram33_right_eq box27924_12_gram34_checked box27924_12_gram35_checked

private def box27924_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram32_right.bind (run row27924Orientation.signs 20 0xb475b753b397b753a7819781b897b397a3849173b753978185718541534191738173547143717031))).map Grid.toRows)
private def box27924_12_gram36_run0 : Option (Grid 12) := box27924_12_gram36_run0Rows.map Grid.ofRows
private theorem box27924_12_gram36_run0_eq : (box27924_12_gram32_right.bind (run row27924Orientation.signs 20 0xb475b753b397b753a7819781b897b397a3849173b753978185718541534191738173547143717031)) = box27924_12_gram36_run0 := by decide +kernel

private theorem box27924_12_gram36_run : box27924_12_gram32_right.bind (run row27924Orientation.signs 20 0xb475b753b397b753a7819781b897b397a3849173b753978185718541534191738173547143717031) = box27924_12_gram36_run0 :=
  box27924_12_gram36_run0_eq

private def box27924_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram36_run0 0 0 3 7 (35921718501752) false).map Grid.toRows)
private def box27924_12_gram36_left : Option (Grid 12) := box27924_12_gram36_leftRows.map Grid.ofRows
private theorem box27924_12_gram36_left_eq : splitChild? row27924Orientation.signs box27924_12_gram36_run0 0 0 3 7 (35921718501752) false = box27924_12_gram36_left := by decide +kernel

private def box27924_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram36_run0 0 0 3 7 (35921718501752) true).map Grid.toRows)
private def box27924_12_gram36_right : Option (Grid 12) := box27924_12_gram36_rightRows.map Grid.ofRows
private theorem box27924_12_gram36_right_eq : splitChild? row27924Orientation.signs box27924_12_gram36_run0 0 0 3 7 (35921718501752) true = box27924_12_gram36_right := by decide +kernel

private def box27924_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram36_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba74a174a793b273927391732173b753a352a2919781534121903270b397a2b6b475ba84a584a184a57497839183b87385738473b273927352738173b753437170313270))).map Grid.toRows)
private def box27924_12_gram37_run0 : Option (Grid 12) := box27924_12_gram37_run0Rows.map Grid.ofRows
private theorem box27924_12_gram37_run0_eq : (box27924_12_gram36_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba74a174a793b273927391732173b753a352a2919781534121903270b397a2b6b475ba84a584a184a57497839183b87385738473b273927352738173b753437170313270)) = box27924_12_gram37_run0 := by decide +kernel

private def box27924_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram37_run0.bind (run row27924Orientation.signs 4 0x21a9a2b6ba74a174))).map Grid.toRows)
private def box27924_12_gram37_run32 : Option (Grid 12) := box27924_12_gram37_run32Rows.map Grid.ofRows
private theorem box27924_12_gram37_run32_eq : (box27924_12_gram37_run0.bind (run row27924Orientation.signs 4 0x21a9a2b6ba74a174)) = box27924_12_gram37_run32 := by decide +kernel

private theorem box27924_12_gram37_run : box27924_12_gram36_left.bind (run row27924Orientation.signs 36 0x21a9a2b6ba74a174a793b273927391732173b753a352a2919781534121903270b397a2b6b475ba84a584a184a57497839183b87385738473b273927352738173b753437170313270) = box27924_12_gram37_run32 :=
  run_from_eq row27924Orientation.signs 32 4 0x21a9a2b6ba74a174a793b273927391732173b753a352a2919781534121903270b397a2b6b475ba84a584a184a57497839183b87385738473b273927352738173b753437170313270 box27924_12_gram37_run0_eq (box27924_12_gram37_run32_eq)

def box27924_12_gram37 : Tree 12 := .close 36 0x21a9a2b6ba74a174a793b273927391732173b753a352a2919781534121903270b397a2b6b475ba84a584a184a57497839183b87385738473b273927352738173b753437170313270
private theorem box27924_12_gram37_checked : box27924_12_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram37_run (by decide +kernel)

private def box27924_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram36_right.bind (run row27924Orientation.signs 27 0x21a9a2b6ba74a174a793b27392732173b753a253a35253413270b397a2b6b475ba84a574a7939783b873b2735273b753437170313270))).map Grid.toRows)
private def box27924_12_gram38_run0 : Option (Grid 12) := box27924_12_gram38_run0Rows.map Grid.ofRows
private theorem box27924_12_gram38_run0_eq : (box27924_12_gram36_right.bind (run row27924Orientation.signs 27 0x21a9a2b6ba74a174a793b27392732173b753a253a35253413270b397a2b6b475ba84a574a7939783b873b2735273b753437170313270)) = box27924_12_gram38_run0 := by decide +kernel

private theorem box27924_12_gram38_run : box27924_12_gram36_right.bind (run row27924Orientation.signs 27 0x21a9a2b6ba74a174a793b27392732173b753a253a35253413270b397a2b6b475ba84a574a7939783b873b2735273b753437170313270) = box27924_12_gram38_run0 :=
  box27924_12_gram38_run0_eq

def box27924_12_gram38 : Tree 12 := .close 27 0x21a9a2b6ba74a174a793b27392732173b753a253a35253413270b397a2b6b475ba84a574a7939783b873b2735273b753437170313270
private theorem box27924_12_gram38_checked : box27924_12_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram38_run (by decide +kernel)

def box27924_12_gram36 : Tree 12 := .split 20 0xb475b753b397b753a7819781b897b397a3849173b753978185718541534191738173547143717031 3 7 (35921718501752) box27924_12_gram37 box27924_12_gram38
private theorem box27924_12_gram36_checked : box27924_12_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram36_run box27924_12_gram36_left_eq box27924_12_gram36_right_eq box27924_12_gram37_checked box27924_12_gram38_checked

def box27924_12_gram32 : Tree 12 := .split 7 0x9230327091b39783b173b7537031 1 7 (-80561953244260) box27924_12_gram33 box27924_12_gram36
private theorem box27924_12_gram32_checked : box27924_12_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram32_run box27924_12_gram32_left_eq box27924_12_gram32_right_eq box27924_12_gram33_checked box27924_12_gram36_checked

private def box27924_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram31_right.bind (run row27924Orientation.signs 6 0xb89792838273327097837031))).map Grid.toRows)
private def box27924_12_gram39_run0 : Option (Grid 12) := box27924_12_gram39_run0Rows.map Grid.ofRows
private theorem box27924_12_gram39_run0_eq : (box27924_12_gram31_right.bind (run row27924Orientation.signs 6 0xb89792838273327097837031)) = box27924_12_gram39_run0 := by decide +kernel

private theorem box27924_12_gram39_run : box27924_12_gram31_right.bind (run row27924Orientation.signs 6 0xb89792838273327097837031) = box27924_12_gram39_run0 :=
  box27924_12_gram39_run0_eq

private def box27924_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram39_run0 0 0 1 7 (-80561953244260) false).map Grid.toRows)
private def box27924_12_gram39_left : Option (Grid 12) := box27924_12_gram39_leftRows.map Grid.ofRows
private theorem box27924_12_gram39_left_eq : splitChild? row27924Orientation.signs box27924_12_gram39_run0 0 0 1 7 (-80561953244260) false = box27924_12_gram39_left := by decide +kernel

private def box27924_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram39_run0 0 0 1 7 (-80561953244260) true).map Grid.toRows)
private def box27924_12_gram39_right : Option (Grid 12) := box27924_12_gram39_rightRows.map Grid.ofRows
private theorem box27924_12_gram39_right_eq : splitChild? row27924Orientation.signs box27924_12_gram39_run0 0 0 1 7 (-80561953244260) true = box27924_12_gram39_right := by decide +kernel

private def box27924_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram39_left.bind (run row27924Orientation.signs 10 0xb397b753b397b753847153418173547143718271))).map Grid.toRows)
private def box27924_12_gram40_run0 : Option (Grid 12) := box27924_12_gram40_run0Rows.map Grid.ofRows
private theorem box27924_12_gram40_run0_eq : (box27924_12_gram39_left.bind (run row27924Orientation.signs 10 0xb397b753b397b753847153418173547143718271)) = box27924_12_gram40_run0 := by decide +kernel

private theorem box27924_12_gram40_run : box27924_12_gram39_left.bind (run row27924Orientation.signs 10 0xb397b753b397b753847153418173547143718271) = box27924_12_gram40_run0 :=
  box27924_12_gram40_run0_eq

private def box27924_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram40_run0 0 0 3 7 (54588832536340) false).map Grid.toRows)
private def box27924_12_gram40_left : Option (Grid 12) := box27924_12_gram40_leftRows.map Grid.ofRows
private theorem box27924_12_gram40_left_eq : splitChild? row27924Orientation.signs box27924_12_gram40_run0 0 0 3 7 (54588832536340) false = box27924_12_gram40_left := by decide +kernel

private def box27924_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram40_run0 0 0 3 7 (54588832536340) true).map Grid.toRows)
private def box27924_12_gram40_right : Option (Grid 12) := box27924_12_gram40_rightRows.map Grid.ofRows
private theorem box27924_12_gram40_right_eq : splitChild? row27924Orientation.signs box27924_12_gram40_run0 0 0 3 7 (54588832536340) true = box27924_12_gram40_right := by decide +kernel

private def box27924_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram40_left.bind (run row27924Orientation.signs 25 0x21a8a2b6ba84a174b873b27382732173b753a7918471b45153413270b397b197b475b175a184978391738173b75343717031))).map Grid.toRows)
private def box27924_12_gram41_run0 : Option (Grid 12) := box27924_12_gram41_run0Rows.map Grid.ofRows
private theorem box27924_12_gram41_run0_eq : (box27924_12_gram40_left.bind (run row27924Orientation.signs 25 0x21a8a2b6ba84a174b873b27382732173b753a7918471b45153413270b397b197b475b175a184978391738173b75343717031)) = box27924_12_gram41_run0 := by decide +kernel

private theorem box27924_12_gram41_run : box27924_12_gram40_left.bind (run row27924Orientation.signs 25 0x21a8a2b6ba84a174b873b27382732173b753a7918471b45153413270b397b197b475b175a184978391738173b75343717031) = box27924_12_gram41_run0 :=
  box27924_12_gram41_run0_eq

def box27924_12_gram41 : Tree 12 := .close 25 0x21a8a2b6ba84a174b873b27382732173b753a7918471b45153413270b397b197b475b175a184978391738173b75343717031
private theorem box27924_12_gram41_checked : box27924_12_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram41_run (by decide +kernel)

private def box27924_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram40_right.bind (run row27924Orientation.signs 24 0x21a9a2b6ba84a174b873b27392732173b753a791a281847153413270b397b475a1849783917381732173b75343717031))).map Grid.toRows)
private def box27924_12_gram42_run0 : Option (Grid 12) := box27924_12_gram42_run0Rows.map Grid.ofRows
private theorem box27924_12_gram42_run0_eq : (box27924_12_gram40_right.bind (run row27924Orientation.signs 24 0x21a9a2b6ba84a174b873b27392732173b753a791a281847153413270b397b475a1849783917381732173b75343717031)) = box27924_12_gram42_run0 := by decide +kernel

private theorem box27924_12_gram42_run : box27924_12_gram40_right.bind (run row27924Orientation.signs 24 0x21a9a2b6ba84a174b873b27392732173b753a791a281847153413270b397b475a1849783917381732173b75343717031) = box27924_12_gram42_run0 :=
  box27924_12_gram42_run0_eq

def box27924_12_gram42 : Tree 12 := .close 24 0x21a9a2b6ba84a174b873b27392732173b753a791a281847153413270b397b475a1849783917381732173b75343717031
private theorem box27924_12_gram42_checked : box27924_12_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram42_run (by decide +kernel)

def box27924_12_gram40 : Tree 12 := .split 10 0xb397b753b397b753847153418173547143718271 3 7 (54588832536340) box27924_12_gram41 box27924_12_gram42
private theorem box27924_12_gram40_checked : box27924_12_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram40_run box27924_12_gram40_left_eq box27924_12_gram40_right_eq box27924_12_gram41_checked box27924_12_gram42_checked

private def box27924_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram39_right.bind (run row27924Orientation.signs 14 0xa791b397b475a384b75384715341b89791738173b753547143717031))).map Grid.toRows)
private def box27924_12_gram43_run0 : Option (Grid 12) := box27924_12_gram43_run0Rows.map Grid.ofRows
private theorem box27924_12_gram43_run0_eq : (box27924_12_gram39_right.bind (run row27924Orientation.signs 14 0xa791b397b475a384b75384715341b89791738173b753547143717031)) = box27924_12_gram43_run0 := by decide +kernel

private theorem box27924_12_gram43_run : box27924_12_gram39_right.bind (run row27924Orientation.signs 14 0xa791b397b475a384b75384715341b89791738173b753547143717031) = box27924_12_gram43_run0 :=
  box27924_12_gram43_run0_eq

private def box27924_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram43_run0 0 0 3 7 (54588832536340) false).map Grid.toRows)
private def box27924_12_gram43_left : Option (Grid 12) := box27924_12_gram43_leftRows.map Grid.ofRows
private theorem box27924_12_gram43_left_eq : splitChild? row27924Orientation.signs box27924_12_gram43_run0 0 0 3 7 (54588832536340) false = box27924_12_gram43_left := by decide +kernel

private def box27924_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram43_run0 0 0 3 7 (54588832536340) true).map Grid.toRows)
private def box27924_12_gram43_right : Option (Grid 12) := box27924_12_gram43_rightRows.map Grid.ofRows
private theorem box27924_12_gram43_right_eq : splitChild? row27924Orientation.signs box27924_12_gram43_run0 0 0 3 7 (54588832536340) true = box27924_12_gram43_right := by decide +kernel

private def box27924_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram43_left.bind (run row27924Orientation.signs 32 0x21a8a2b6ba74a174a793b27382732173b753a352a281b45153413270b397b197a2b6b475b175ba84a184a574a7939783b873b27382735273917381732173b753437170313270))).map Grid.toRows)
private def box27924_12_gram44_run0 : Option (Grid 12) := box27924_12_gram44_run0Rows.map Grid.ofRows
private theorem box27924_12_gram44_run0_eq : (box27924_12_gram43_left.bind (run row27924Orientation.signs 32 0x21a8a2b6ba74a174a793b27382732173b753a352a281b45153413270b397b197a2b6b475b175ba84a184a574a7939783b873b27382735273917381732173b753437170313270)) = box27924_12_gram44_run0 := by decide +kernel

private def box27924_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram44_run0.bind (run row27924Orientation.signs 3 0x21a8a2b6ba74))).map Grid.toRows)
private def box27924_12_gram44_run32 : Option (Grid 12) := box27924_12_gram44_run32Rows.map Grid.ofRows
private theorem box27924_12_gram44_run32_eq : (box27924_12_gram44_run0.bind (run row27924Orientation.signs 3 0x21a8a2b6ba74)) = box27924_12_gram44_run32 := by decide +kernel

private theorem box27924_12_gram44_run : box27924_12_gram43_left.bind (run row27924Orientation.signs 35 0x21a8a2b6ba74a174a793b27382732173b753a352a281b45153413270b397b197a2b6b475b175ba84a184a574a7939783b873b27382735273917381732173b753437170313270) = box27924_12_gram44_run32 :=
  run_from_eq row27924Orientation.signs 32 3 0x21a8a2b6ba74a174a793b27382732173b753a352a281b45153413270b397b197a2b6b475b175ba84a184a574a7939783b873b27382735273917381732173b753437170313270 box27924_12_gram44_run0_eq (box27924_12_gram44_run32_eq)

def box27924_12_gram44 : Tree 12 := .close 35 0x21a8a2b6ba74a174a793b27382732173b753a352a281b45153413270b397b197a2b6b475b175ba84a184a574a7939783b873b27382735273917381732173b753437170313270
private theorem box27924_12_gram44_checked : box27924_12_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram44_run (by decide +kernel)

private def box27924_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram43_right.bind (run row27924Orientation.signs 28 0x7321321021a9a2b6ba84a174b873b273927391732173b753a791a281847153413270b397b475a1849783827381732173b753437170313270))).map Grid.toRows)
private def box27924_12_gram45_run0 : Option (Grid 12) := box27924_12_gram45_run0Rows.map Grid.ofRows
private theorem box27924_12_gram45_run0_eq : (box27924_12_gram43_right.bind (run row27924Orientation.signs 28 0x7321321021a9a2b6ba84a174b873b273927391732173b753a791a281847153413270b397b475a1849783827381732173b753437170313270)) = box27924_12_gram45_run0 := by decide +kernel

private theorem box27924_12_gram45_run : box27924_12_gram43_right.bind (run row27924Orientation.signs 28 0x7321321021a9a2b6ba84a174b873b273927391732173b753a791a281847153413270b397b475a1849783827381732173b753437170313270) = box27924_12_gram45_run0 :=
  box27924_12_gram45_run0_eq

def box27924_12_gram45 : Tree 12 := .close 28 0x7321321021a9a2b6ba84a174b873b273927391732173b753a791a281847153413270b397b475a1849783827381732173b753437170313270
private theorem box27924_12_gram45_checked : box27924_12_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram45_run (by decide +kernel)

def box27924_12_gram43 : Tree 12 := .split 14 0xa791b397b475a384b75384715341b89791738173b753547143717031 3 7 (54588832536340) box27924_12_gram44 box27924_12_gram45
private theorem box27924_12_gram43_checked : box27924_12_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram43_run box27924_12_gram43_left_eq box27924_12_gram43_right_eq box27924_12_gram44_checked box27924_12_gram45_checked

def box27924_12_gram39 : Tree 12 := .split 6 0xb89792838273327097837031 1 7 (-80561953244260) box27924_12_gram40 box27924_12_gram43
private theorem box27924_12_gram39_checked : box27924_12_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram39_run box27924_12_gram39_left_eq box27924_12_gram39_right_eq box27924_12_gram40_checked box27924_12_gram43_checked

def box27924_12_gram31 : Tree 12 := .split 2 0x43755471 3 7 (45255275519046) box27924_12_gram32 box27924_12_gram39
private theorem box27924_12_gram31_checked : box27924_12_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram31_run box27924_12_gram31_left_eq box27924_12_gram31_right_eq box27924_12_gram32_checked box27924_12_gram39_checked

def box27924_12_gram17 : Tree 12 := .split 0 0x0 1 7 (-91356711596220) box27924_12_gram18 box27924_12_gram31
theorem box27924_12_gram17_checked : box27924_12_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram17_run box27924_12_gram17_left_eq box27924_12_gram17_right_eq box27924_12_gram18_checked box27924_12_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
