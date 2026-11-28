module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.Bounds

/-! # Gram checks for row 27924 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27924_10_gram17_run : box27924_10_gram16_left.bind (run row27924Orientation.signs 0 0x0) = box27924_10_gram16_left :=
  run_from_zero row27924Orientation.signs 0 box27924_10_gram16_left

private def box27924_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram16_left 0 0 1 7 (-90975723021934) false).map Grid.toRows)
private def box27924_10_gram17_left : Option (Grid 12) := box27924_10_gram17_leftRows.map Grid.ofRows
private theorem box27924_10_gram17_left_eq : splitChild? row27924Orientation.signs box27924_10_gram16_left 0 0 1 7 (-90975723021934) false = box27924_10_gram17_left := by decide +kernel

private def box27924_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram16_left 0 0 1 7 (-90975723021934) true).map Grid.toRows)
private def box27924_10_gram17_right : Option (Grid 12) := box27924_10_gram17_rightRows.map Grid.ofRows
private theorem box27924_10_gram17_right_eq : splitChild? row27924Orientation.signs box27924_10_gram16_left 0 0 1 7 (-90975723021934) true = box27924_10_gram17_right := by decide +kernel

private def box27924_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram17_left.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_10_gram18_run0 : Option (Grid 12) := box27924_10_gram18_run0Rows.map Grid.ofRows
private theorem box27924_10_gram18_run0_eq : (box27924_10_gram17_left.bind (run row27924Orientation.signs 1 0x5471)) = box27924_10_gram18_run0 := by decide +kernel

private theorem box27924_10_gram18_run : box27924_10_gram17_left.bind (run row27924Orientation.signs 1 0x5471) = box27924_10_gram18_run0 :=
  box27924_10_gram18_run0_eq

private def box27924_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram18_run0 0 0 3 7 (43360718119471) false).map Grid.toRows)
private def box27924_10_gram18_left : Option (Grid 12) := box27924_10_gram18_leftRows.map Grid.ofRows
private theorem box27924_10_gram18_left_eq : splitChild? row27924Orientation.signs box27924_10_gram18_run0 0 0 3 7 (43360718119471) false = box27924_10_gram18_left := by decide +kernel

private def box27924_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram18_run0 0 0 3 7 (43360718119471) true).map Grid.toRows)
private def box27924_10_gram18_right : Option (Grid 12) := box27924_10_gram18_rightRows.map Grid.ofRows
private theorem box27924_10_gram18_right_eq : splitChild? row27924Orientation.signs box27924_10_gram18_run0 0 0 3 7 (43360718119471) true = box27924_10_gram18_right := by decide +kernel

private def box27924_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram18_left.bind (run row27924Orientation.signs 8 0x92303270437591b39783b173b7537031))).map Grid.toRows)
private def box27924_10_gram19_run0 : Option (Grid 12) := box27924_10_gram19_run0Rows.map Grid.ofRows
private theorem box27924_10_gram19_run0_eq : (box27924_10_gram18_left.bind (run row27924Orientation.signs 8 0x92303270437591b39783b173b7537031)) = box27924_10_gram19_run0 := by decide +kernel

private theorem box27924_10_gram19_run : box27924_10_gram18_left.bind (run row27924Orientation.signs 8 0x92303270437591b39783b173b7537031) = box27924_10_gram19_run0 :=
  box27924_10_gram19_run0_eq

private def box27924_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram19_run0 0 0 1 7 (-102070723714881) false).map Grid.toRows)
private def box27924_10_gram19_left : Option (Grid 12) := box27924_10_gram19_leftRows.map Grid.ofRows
private theorem box27924_10_gram19_left_eq : splitChild? row27924Orientation.signs box27924_10_gram19_run0 0 0 1 7 (-102070723714881) false = box27924_10_gram19_left := by decide +kernel

private def box27924_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram19_run0 0 0 1 7 (-102070723714881) true).map Grid.toRows)
private def box27924_10_gram19_right : Option (Grid 12) := box27924_10_gram19_rightRows.map Grid.ofRows
private theorem box27924_10_gram19_right_eq : splitChild? row27924Orientation.signs box27924_10_gram19_run0 0 0 1 7 (-102070723714881) true = box27924_10_gram19_right := by decide +kernel

private def box27924_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram19_left.bind (run row27924Orientation.signs 8 0xb451b475b175b7535341547143717031))).map Grid.toRows)
private def box27924_10_gram20_run0 : Option (Grid 12) := box27924_10_gram20_run0Rows.map Grid.ofRows
private theorem box27924_10_gram20_run0_eq : (box27924_10_gram19_left.bind (run row27924Orientation.signs 8 0xb451b475b175b7535341547143717031)) = box27924_10_gram20_run0 := by decide +kernel

private theorem box27924_10_gram20_run : box27924_10_gram19_left.bind (run row27924Orientation.signs 8 0xb451b475b175b7535341547143717031) = box27924_10_gram20_run0 :=
  box27924_10_gram20_run0_eq

private def box27924_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram20_run0 0 0 3 7 (33883218491860) false).map Grid.toRows)
private def box27924_10_gram20_left : Option (Grid 12) := box27924_10_gram20_leftRows.map Grid.ofRows
private theorem box27924_10_gram20_left_eq : splitChild? row27924Orientation.signs box27924_10_gram20_run0 0 0 3 7 (33883218491860) false = box27924_10_gram20_left := by decide +kernel

private def box27924_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram20_run0 0 0 3 7 (33883218491860) true).map Grid.toRows)
private def box27924_10_gram20_right : Option (Grid 12) := box27924_10_gram20_rightRows.map Grid.ofRows
private theorem box27924_10_gram20_right_eq : splitChild? row27924Orientation.signs box27924_10_gram20_run0 0 0 3 7 (33883218491860) true = box27924_10_gram20_right := by decide +kernel

private def box27924_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram20_left.bind (run row27924Orientation.signs 27 0xa174a793a392a19292a1a2919271a32192703270a2b6ba84a18497839083b8738473b27392739173817321738073b753437170313270))).map Grid.toRows)
private def box27924_10_gram21_run0 : Option (Grid 12) := box27924_10_gram21_run0Rows.map Grid.ofRows
private theorem box27924_10_gram21_run0_eq : (box27924_10_gram20_left.bind (run row27924Orientation.signs 27 0xa174a793a392a19292a1a2919271a32192703270a2b6ba84a18497839083b8738473b27392739173817321738073b753437170313270)) = box27924_10_gram21_run0 := by decide +kernel

private theorem box27924_10_gram21_run : box27924_10_gram20_left.bind (run row27924Orientation.signs 27 0xa174a793a392a19292a1a2919271a32192703270a2b6ba84a18497839083b8738473b27392739173817321738073b753437170313270) = box27924_10_gram21_run0 :=
  box27924_10_gram21_run0_eq

def box27924_10_gram21 : Tree 12 := .close 27 0xa174a793a392a19292a1a2919271a32192703270a2b6ba84a18497839083b8738473b27392739173817321738073b753437170313270
private theorem box27924_10_gram21_checked : box27924_10_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram21_run (by decide +kernel)

private def box27924_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram20_right.bind (run row27924Orientation.signs 16 0xb2a6ba84b873b273b753b453a281b897b397a184978382738173217343713270))).map Grid.toRows)
private def box27924_10_gram22_run0 : Option (Grid 12) := box27924_10_gram22_run0Rows.map Grid.ofRows
private theorem box27924_10_gram22_run0_eq : (box27924_10_gram20_right.bind (run row27924Orientation.signs 16 0xb2a6ba84b873b273b753b453a281b897b397a184978382738173217343713270)) = box27924_10_gram22_run0 := by decide +kernel

private theorem box27924_10_gram22_run : box27924_10_gram20_right.bind (run row27924Orientation.signs 16 0xb2a6ba84b873b273b753b453a281b897b397a184978382738173217343713270) = box27924_10_gram22_run0 :=
  box27924_10_gram22_run0_eq

def box27924_10_gram22 : Tree 12 := .close 16 0xb2a6ba84b873b273b753b453a281b897b397a184978382738173217343713270
private theorem box27924_10_gram22_checked : box27924_10_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram22_run (by decide +kernel)

def box27924_10_gram20 : Tree 12 := .split 8 0xb451b475b175b7535341547143717031 3 7 (33883218491860) box27924_10_gram21 box27924_10_gram22
private theorem box27924_10_gram20_checked : box27924_10_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram20_run box27924_10_gram20_left_eq box27924_10_gram20_right_eq box27924_10_gram21_checked box27924_10_gram22_checked

private def box27924_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram19_right.bind (run row27924Orientation.signs 8 0xb475b7535341a0414031547143717031))).map Grid.toRows)
private def box27924_10_gram23_run0 : Option (Grid 12) := box27924_10_gram23_run0Rows.map Grid.ofRows
private theorem box27924_10_gram23_run0_eq : (box27924_10_gram19_right.bind (run row27924Orientation.signs 8 0xb475b7535341a0414031547143717031)) = box27924_10_gram23_run0 := by decide +kernel

private theorem box27924_10_gram23_run : box27924_10_gram19_right.bind (run row27924Orientation.signs 8 0xb475b7535341a0414031547143717031) = box27924_10_gram23_run0 :=
  box27924_10_gram23_run0_eq

private def box27924_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram23_run0 0 0 3 7 (33883218491860) false).map Grid.toRows)
private def box27924_10_gram23_left : Option (Grid 12) := box27924_10_gram23_leftRows.map Grid.ofRows
private theorem box27924_10_gram23_left_eq : splitChild? row27924Orientation.signs box27924_10_gram23_run0 0 0 3 7 (33883218491860) false = box27924_10_gram23_left := by decide +kernel

private def box27924_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram23_run0 0 0 3 7 (33883218491860) true).map Grid.toRows)
private def box27924_10_gram23_right : Option (Grid 12) := box27924_10_gram23_rightRows.map Grid.ofRows
private theorem box27924_10_gram23_right_eq : splitChild? row27924Orientation.signs box27924_10_gram23_run0 0 0 3 7 (33883218491860) true = box27924_10_gram23_right := by decide +kernel

private def box27924_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram23_left.bind (run row27924Orientation.signs 27 0x90a490a2a092a07292a1a291a091943140319270a2b6ba84a184a08497839083b8738473b2739273917321738073b753437170313270))).map Grid.toRows)
private def box27924_10_gram24_run0 : Option (Grid 12) := box27924_10_gram24_run0Rows.map Grid.ofRows
private theorem box27924_10_gram24_run0_eq : (box27924_10_gram23_left.bind (run row27924Orientation.signs 27 0x90a490a2a092a07292a1a291a091943140319270a2b6ba84a184a08497839083b8738473b2739273917321738073b753437170313270)) = box27924_10_gram24_run0 := by decide +kernel

private theorem box27924_10_gram24_run : box27924_10_gram23_left.bind (run row27924Orientation.signs 27 0x90a490a2a092a07292a1a291a091943140319270a2b6ba84a184a08497839083b8738473b2739273917321738073b753437170313270) = box27924_10_gram24_run0 :=
  box27924_10_gram24_run0_eq

def box27924_10_gram24 : Tree 12 := .close 27 0x90a490a2a092a07292a1a291a091943140319270a2b6ba84a184a08497839083b8738473b2739273917321738073b753437170313270
private theorem box27924_10_gram24_checked : box27924_10_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram24_run (by decide +kernel)

private def box27924_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram23_right.bind (run row27924Orientation.signs 24 0xb2a6ba84b873b273b753b453a291847192703270b897b397b475a1849783908392739173817321738073b75370313270))).map Grid.toRows)
private def box27924_10_gram25_run0 : Option (Grid 12) := box27924_10_gram25_run0Rows.map Grid.ofRows
private theorem box27924_10_gram25_run0_eq : (box27924_10_gram23_right.bind (run row27924Orientation.signs 24 0xb2a6ba84b873b273b753b453a291847192703270b897b397b475a1849783908392739173817321738073b75370313270)) = box27924_10_gram25_run0 := by decide +kernel

private theorem box27924_10_gram25_run : box27924_10_gram23_right.bind (run row27924Orientation.signs 24 0xb2a6ba84b873b273b753b453a291847192703270b897b397b475a1849783908392739173817321738073b75370313270) = box27924_10_gram25_run0 :=
  box27924_10_gram25_run0_eq

def box27924_10_gram25 : Tree 12 := .close 24 0xb2a6ba84b873b273b753b453a291847192703270b897b397b475a1849783908392739173817321738073b75370313270
private theorem box27924_10_gram25_checked : box27924_10_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram25_run (by decide +kernel)

def box27924_10_gram23 : Tree 12 := .split 8 0xb475b7535341a0414031547143717031 3 7 (33883218491860) box27924_10_gram24 box27924_10_gram25
private theorem box27924_10_gram23_checked : box27924_10_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram23_run box27924_10_gram23_left_eq box27924_10_gram23_right_eq box27924_10_gram24_checked box27924_10_gram25_checked

def box27924_10_gram19 : Tree 12 := .split 8 0x92303270437591b39783b173b7537031 1 7 (-102070723714881) box27924_10_gram20 box27924_10_gram23
private theorem box27924_10_gram19_checked : box27924_10_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram19_run box27924_10_gram19_left_eq box27924_10_gram19_right_eq box27924_10_gram20_checked box27924_10_gram23_checked

private def box27924_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram18_right.bind (run row27924Orientation.signs 8 0x8597957353414371b897437597835371))).map Grid.toRows)
private def box27924_10_gram26_run0 : Option (Grid 12) := box27924_10_gram26_run0Rows.map Grid.ofRows
private theorem box27924_10_gram26_run0_eq : (box27924_10_gram18_right.bind (run row27924Orientation.signs 8 0x8597957353414371b897437597835371)) = box27924_10_gram26_run0 := by decide +kernel

private theorem box27924_10_gram26_run : box27924_10_gram18_right.bind (run row27924Orientation.signs 8 0x8597957353414371b897437597835371) = box27924_10_gram26_run0 :=
  box27924_10_gram26_run0_eq

private def box27924_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram26_run0 0 0 1 7 (-102070723714881) false).map Grid.toRows)
private def box27924_10_gram26_left : Option (Grid 12) := box27924_10_gram26_leftRows.map Grid.ofRows
private theorem box27924_10_gram26_left_eq : splitChild? row27924Orientation.signs box27924_10_gram26_run0 0 0 1 7 (-102070723714881) false = box27924_10_gram26_left := by decide +kernel

private def box27924_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram26_run0 0 0 1 7 (-102070723714881) true).map Grid.toRows)
private def box27924_10_gram26_right : Option (Grid 12) := box27924_10_gram26_rightRows.map Grid.ofRows
private theorem box27924_10_gram26_right_eq : splitChild? row27924Orientation.signs box27924_10_gram26_run0 0 0 1 7 (-102070723714881) true = box27924_10_gram26_right := by decide +kernel

private def box27924_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram26_left.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6ba84ba53a562a352a281b4515287a2b6b175a584a18465b3b873b2738273b753ba4365b28471a541213063203210b397b475a184b2738173b753b2536352605221303210b397528781758573b753534150414031213085715471437182713271))).map Grid.toRows)
private def box27924_10_gram27_run0 : Option (Grid 12) := box27924_10_gram27_run0Rows.map Grid.ofRows
private theorem box27924_10_gram27_run0_eq : (box27924_10_gram26_left.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6ba84ba53a562a352a281b4515287a2b6b175a584a18465b3b873b2738273b753ba4365b28471a541213063203210b397b475a184b2738173b753b2536352605221303210b397528781758573b753534150414031213085715471437182713271)) = box27924_10_gram27_run0 := by decide +kernel

private def box27924_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram27_run0.bind (run row27924Orientation.signs 21 0x321021a832b7a2b6b2a6ba84ba53a562a352a281b4515287a2b6b175a584a18465b3b873b2738273b753))).map Grid.toRows)
private def box27924_10_gram27_run32 : Option (Grid 12) := box27924_10_gram27_run32Rows.map Grid.ofRows
private theorem box27924_10_gram27_run32_eq : (box27924_10_gram27_run0.bind (run row27924Orientation.signs 21 0x321021a832b7a2b6b2a6ba84ba53a562a352a281b4515287a2b6b175a584a18465b3b873b2738273b753)) = box27924_10_gram27_run32 := by decide +kernel

private theorem box27924_10_gram27_run : box27924_10_gram26_left.bind (run row27924Orientation.signs 53 0x321021a832b7a2b6b2a6ba84ba53a562a352a281b4515287a2b6b175a584a18465b3b873b2738273b753ba4365b28471a541213063203210b397b475a184b2738173b753b2536352605221303210b397528781758573b753534150414031213085715471437182713271) = box27924_10_gram27_run32 :=
  run_from_eq row27924Orientation.signs 32 21 0x321021a832b7a2b6b2a6ba84ba53a562a352a281b4515287a2b6b175a584a18465b3b873b2738273b753ba4365b28471a541213063203210b397b475a184b2738173b753b2536352605221303210b397528781758573b753534150414031213085715471437182713271 box27924_10_gram27_run0_eq (box27924_10_gram27_run32_eq)

def box27924_10_gram27 : Tree 12 := .close 53 0x321021a832b7a2b6b2a6ba84ba53a562a352a281b4515287a2b6b175a584a18465b3b873b2738273b753ba4365b28471a541213063203210b397b475a184b2738173b753b2536352605221303210b397528781758573b753534150414031213085715471437182713271
private theorem box27924_10_gram27_checked : box27924_10_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram27_run (by decide +kernel)

private def box27924_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram26_right.bind (run row27924Orientation.signs 32 0x72317321321021a9a2b6ba84a174b873b273ba53b753a352a791a281b451b397a2b6b475b175a574a174b273ba53b753a791b397a584a184a57485739273827352732173b753a791928184715341327092303210b397a1849173817321739073b753547143717031))).map Grid.toRows)
private def box27924_10_gram28_run0 : Option (Grid 12) := box27924_10_gram28_run0Rows.map Grid.ofRows
private theorem box27924_10_gram28_run0_eq : (box27924_10_gram26_right.bind (run row27924Orientation.signs 32 0x72317321321021a9a2b6ba84a174b873b273ba53b753a352a791a281b451b397a2b6b475b175a574a174b273ba53b753a791b397a584a184a57485739273827352732173b753a791928184715341327092303210b397a1849173817321739073b753547143717031)) = box27924_10_gram28_run0 := by decide +kernel

private def box27924_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram28_run0.bind (run row27924Orientation.signs 20 0x72317321321021a9a2b6ba84a174b873b273ba53b753a352a791a281b451b397a2b6b475b175a574))).map Grid.toRows)
private def box27924_10_gram28_run32 : Option (Grid 12) := box27924_10_gram28_run32Rows.map Grid.ofRows
private theorem box27924_10_gram28_run32_eq : (box27924_10_gram28_run0.bind (run row27924Orientation.signs 20 0x72317321321021a9a2b6ba84a174b873b273ba53b753a352a791a281b451b397a2b6b475b175a574)) = box27924_10_gram28_run32 := by decide +kernel

private theorem box27924_10_gram28_run : box27924_10_gram26_right.bind (run row27924Orientation.signs 52 0x72317321321021a9a2b6ba84a174b873b273ba53b753a352a791a281b451b397a2b6b475b175a574a174b273ba53b753a791b397a584a184a57485739273827352732173b753a791928184715341327092303210b397a1849173817321739073b753547143717031) = box27924_10_gram28_run32 :=
  run_from_eq row27924Orientation.signs 32 20 0x72317321321021a9a2b6ba84a174b873b273ba53b753a352a791a281b451b397a2b6b475b175a574a174b273ba53b753a791b397a584a184a57485739273827352732173b753a791928184715341327092303210b397a1849173817321739073b753547143717031 box27924_10_gram28_run0_eq (box27924_10_gram28_run32_eq)

def box27924_10_gram28 : Tree 12 := .close 52 0x72317321321021a9a2b6ba84a174b873b273ba53b753a352a791a281b451b397a2b6b475b175a574a174b273ba53b753a791b397a584a184a57485739273827352732173b753a791928184715341327092303210b397a1849173817321739073b753547143717031
private theorem box27924_10_gram28_checked : box27924_10_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram28_run (by decide +kernel)

def box27924_10_gram26 : Tree 12 := .split 8 0x8597957353414371b897437597835371 1 7 (-102070723714881) box27924_10_gram27 box27924_10_gram28
private theorem box27924_10_gram26_checked : box27924_10_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram26_run box27924_10_gram26_left_eq box27924_10_gram26_right_eq box27924_10_gram27_checked box27924_10_gram28_checked

def box27924_10_gram18 : Tree 12 := .split 1 0x5471 3 7 (43360718119471) box27924_10_gram19 box27924_10_gram26
private theorem box27924_10_gram18_checked : box27924_10_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram18_run box27924_10_gram18_left_eq box27924_10_gram18_right_eq box27924_10_gram19_checked box27924_10_gram26_checked

private def box27924_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram17_right.bind (run row27924Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27924_10_gram29_run0 : Option (Grid 12) := box27924_10_gram29_run0Rows.map Grid.ofRows
private theorem box27924_10_gram29_run0_eq : (box27924_10_gram17_right.bind (run row27924Orientation.signs 2 0x43755471)) = box27924_10_gram29_run0 := by decide +kernel

private theorem box27924_10_gram29_run : box27924_10_gram17_right.bind (run row27924Orientation.signs 2 0x43755471) = box27924_10_gram29_run0 :=
  box27924_10_gram29_run0_eq

private def box27924_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram29_run0 0 0 3 7 (43360718119471) false).map Grid.toRows)
private def box27924_10_gram29_left : Option (Grid 12) := box27924_10_gram29_leftRows.map Grid.ofRows
private theorem box27924_10_gram29_left_eq : splitChild? row27924Orientation.signs box27924_10_gram29_run0 0 0 3 7 (43360718119471) false = box27924_10_gram29_left := by decide +kernel

private def box27924_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram29_run0 0 0 3 7 (43360718119471) true).map Grid.toRows)
private def box27924_10_gram29_right : Option (Grid 12) := box27924_10_gram29_rightRows.map Grid.ofRows
private theorem box27924_10_gram29_right_eq : splitChild? row27924Orientation.signs box27924_10_gram29_run0 0 0 3 7 (43360718119471) true = box27924_10_gram29_right := by decide +kernel

private def box27924_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram29_left.bind (run row27924Orientation.signs 8 0x91739230327091b39783b173b7537031))).map Grid.toRows)
private def box27924_10_gram30_run0 : Option (Grid 12) := box27924_10_gram30_run0Rows.map Grid.ofRows
private theorem box27924_10_gram30_run0_eq : (box27924_10_gram29_left.bind (run row27924Orientation.signs 8 0x91739230327091b39783b173b7537031)) = box27924_10_gram30_run0 := by decide +kernel

private theorem box27924_10_gram30_run : box27924_10_gram29_left.bind (run row27924Orientation.signs 8 0x91739230327091b39783b173b7537031) = box27924_10_gram30_run0 :=
  box27924_10_gram30_run0_eq

private def box27924_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram30_run0 0 0 1 7 (-79880722328987) false).map Grid.toRows)
private def box27924_10_gram30_left : Option (Grid 12) := box27924_10_gram30_leftRows.map Grid.ofRows
private theorem box27924_10_gram30_left_eq : splitChild? row27924Orientation.signs box27924_10_gram30_run0 0 0 1 7 (-79880722328987) false = box27924_10_gram30_left := by decide +kernel

private def box27924_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram30_run0 0 0 1 7 (-79880722328987) true).map Grid.toRows)
private def box27924_10_gram30_right : Option (Grid 12) := box27924_10_gram30_rightRows.map Grid.ofRows
private theorem box27924_10_gram30_right_eq : splitChild? row27924Orientation.signs box27924_10_gram30_run0 0 0 1 7 (-79880722328987) true = box27924_10_gram30_right := by decide +kernel

private def box27924_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram30_left.bind (run row27924Orientation.signs 32 0xb397a2b6b475ba84b873b273b173b753a253b451b397b475a574a793b173b753b397b753b397b7539781b39752739173b753a78197815341a04140313270b397b175a384a18491738173b75397815471537143717031))).map Grid.toRows)
private def box27924_10_gram31_run0 : Option (Grid 12) := box27924_10_gram31_run0Rows.map Grid.ofRows
private theorem box27924_10_gram31_run0_eq : (box27924_10_gram30_left.bind (run row27924Orientation.signs 32 0xb397a2b6b475ba84b873b273b173b753a253b451b397b475a574a793b173b753b397b753b397b7539781b39752739173b753a78197815341a04140313270b397b175a384a18491738173b75397815471537143717031)) = box27924_10_gram31_run0 := by decide +kernel

private def box27924_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram31_run0.bind (run row27924Orientation.signs 11 0xb397a2b6b475ba84b873b273b173b753a253b451b397))).map Grid.toRows)
private def box27924_10_gram31_run32 : Option (Grid 12) := box27924_10_gram31_run32Rows.map Grid.ofRows
private theorem box27924_10_gram31_run32_eq : (box27924_10_gram31_run0.bind (run row27924Orientation.signs 11 0xb397a2b6b475ba84b873b273b173b753a253b451b397)) = box27924_10_gram31_run32 := by decide +kernel

private theorem box27924_10_gram31_run : box27924_10_gram30_left.bind (run row27924Orientation.signs 43 0xb397a2b6b475ba84b873b273b173b753a253b451b397b475a574a793b173b753b397b753b397b7539781b39752739173b753a78197815341a04140313270b397b175a384a18491738173b75397815471537143717031) = box27924_10_gram31_run32 :=
  run_from_eq row27924Orientation.signs 32 11 0xb397a2b6b475ba84b873b273b173b753a253b451b397b475a574a793b173b753b397b753b397b7539781b39752739173b753a78197815341a04140313270b397b175a384a18491738173b75397815471537143717031 box27924_10_gram31_run0_eq (box27924_10_gram31_run32_eq)

private def box27924_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram31_run32 0 0 3 7 (33883218491860) false).map Grid.toRows)
private def box27924_10_gram31_left : Option (Grid 12) := box27924_10_gram31_leftRows.map Grid.ofRows
private theorem box27924_10_gram31_left_eq : splitChild? row27924Orientation.signs box27924_10_gram31_run32 0 0 3 7 (33883218491860) false = box27924_10_gram31_left := by decide +kernel

private def box27924_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram31_run32 0 0 3 7 (33883218491860) true).map Grid.toRows)
private def box27924_10_gram31_right : Option (Grid 12) := box27924_10_gram31_rightRows.map Grid.ofRows
private theorem box27924_10_gram31_right_eq : splitChild? row27924Orientation.signs box27924_10_gram31_run32 0 0 3 7 (33883218491860) true = box27924_10_gram31_right := by decide +kernel

private def box27924_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram31_left.bind (run row27924Orientation.signs 22 0x90a2a092a072907292a1a291a0919270a2b6ba84a1849083b8738473b273927321738073b753437170313270))).map Grid.toRows)
private def box27924_10_gram32_run0 : Option (Grid 12) := box27924_10_gram32_run0Rows.map Grid.ofRows
private theorem box27924_10_gram32_run0_eq : (box27924_10_gram31_left.bind (run row27924Orientation.signs 22 0x90a2a092a072907292a1a291a0919270a2b6ba84a1849083b8738473b273927321738073b753437170313270)) = box27924_10_gram32_run0 := by decide +kernel

private theorem box27924_10_gram32_run : box27924_10_gram31_left.bind (run row27924Orientation.signs 22 0x90a2a092a072907292a1a291a0919270a2b6ba84a1849083b8738473b273927321738073b753437170313270) = box27924_10_gram32_run0 :=
  box27924_10_gram32_run0_eq

def box27924_10_gram32 : Tree 12 := .close 22 0x90a2a092a072907292a1a291a0919270a2b6ba84a1849083b8738473b273927321738073b753437170313270
private theorem box27924_10_gram32_checked : box27924_10_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram32_run (by decide +kernel)

private def box27924_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram31_right.bind (run row27924Orientation.signs 20 0x973292a1321021a9a2b6a184ba74a174a7939783b2739273917381732173b753a3525371b4513270))).map Grid.toRows)
private def box27924_10_gram33_run0 : Option (Grid 12) := box27924_10_gram33_run0Rows.map Grid.ofRows
private theorem box27924_10_gram33_run0_eq : (box27924_10_gram31_right.bind (run row27924Orientation.signs 20 0x973292a1321021a9a2b6a184ba74a174a7939783b2739273917381732173b753a3525371b4513270)) = box27924_10_gram33_run0 := by decide +kernel

private theorem box27924_10_gram33_run : box27924_10_gram31_right.bind (run row27924Orientation.signs 20 0x973292a1321021a9a2b6a184ba74a174a7939783b2739273917381732173b753a3525371b4513270) = box27924_10_gram33_run0 :=
  box27924_10_gram33_run0_eq

def box27924_10_gram33 : Tree 12 := .close 20 0x973292a1321021a9a2b6a184ba74a174a7939783b2739273917381732173b753a3525371b4513270
private theorem box27924_10_gram33_checked : box27924_10_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram33_run (by decide +kernel)

def box27924_10_gram31 : Tree 12 := .split 43 0xb397a2b6b475ba84b873b273b173b753a253b451b397b475a574a793b173b753b397b753b397b7539781b39752739173b753a78197815341a04140313270b397b175a384a18491738173b75397815471537143717031 3 7 (33883218491860) box27924_10_gram32 box27924_10_gram33
private theorem box27924_10_gram31_checked : box27924_10_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram31_run box27924_10_gram31_left_eq box27924_10_gram31_right_eq box27924_10_gram32_checked box27924_10_gram33_checked

private def box27924_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram30_right.bind (run row27924Orientation.signs 32 0x90a4a072a0919471a741a190a2b6a174a793b273ba53b753a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a791a091b897b397b475a384a184a084a574a79352739173b753a791978184715341a041504140313270b39791738173907380735073b75397815471537143717031))).map Grid.toRows)
private def box27924_10_gram34_run0 : Option (Grid 12) := box27924_10_gram34_run0Rows.map Grid.ofRows
private theorem box27924_10_gram34_run0_eq : (box27924_10_gram30_right.bind (run row27924Orientation.signs 32 0x90a4a072a0919471a741a190a2b6a174a793b273ba53b753a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a791a091b897b397b475a384a184a084a574a79352739173b753a791978184715341a041504140313270b39791738173907380735073b75397815471537143717031)) = box27924_10_gram34_run0 := by decide +kernel

private def box27924_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram34_run0.bind (run row27924Orientation.signs 32 0x90a4a072a0919471a741a190a2b6a174a793b273ba53b753a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a791))).map Grid.toRows)
private def box27924_10_gram34_run32 : Option (Grid 12) := box27924_10_gram34_run32Rows.map Grid.ofRows
private theorem box27924_10_gram34_run32_eq : (box27924_10_gram34_run0.bind (run row27924Orientation.signs 32 0x90a4a072a0919471a741a190a2b6a174a793b273ba53b753a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a791)) = box27924_10_gram34_run32 := by decide +kernel

private def box27924_10_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram34_run32.bind (run row27924Orientation.signs 6 0x90a4a072a0919471a741a190))).map Grid.toRows)
private def box27924_10_gram34_run64 : Option (Grid 12) := box27924_10_gram34_run64Rows.map Grid.ofRows
private theorem box27924_10_gram34_run64_eq : (box27924_10_gram34_run32.bind (run row27924Orientation.signs 6 0x90a4a072a0919471a741a190)) = box27924_10_gram34_run64 := by decide +kernel

private theorem box27924_10_gram34_run : box27924_10_gram30_right.bind (run row27924Orientation.signs 70 0x90a4a072a0919471a741a190a2b6a174a793b273ba53b753a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a791a091b897b397b475a384a184a084a574a79352739173b753a791978184715341a041504140313270b39791738173907380735073b75397815471537143717031) = box27924_10_gram34_run64 :=
  run_from_eq row27924Orientation.signs 32 38 0x90a4a072a0919471a741a190a2b6a174a793b273ba53b753a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a791a091b897b397b475a384a184a084a574a79352739173b753a791978184715341a041504140313270b39791738173907380735073b75397815471537143717031 box27924_10_gram34_run0_eq (run_from_eq row27924Orientation.signs 32 6 0x90a4a072a0919471a741a190a2b6a174a793b273ba53b753a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a791 box27924_10_gram34_run32_eq (box27924_10_gram34_run64_eq))

def box27924_10_gram34 : Tree 12 := .close 70 0x90a4a072a0919471a741a190a2b6a174a793b273ba53b753a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a791a091b897b397b475a384a184a084a574a79352739173b753a791978184715341a041504140313270b39791738173907380735073b75397815471537143717031
private theorem box27924_10_gram34_checked : box27924_10_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram34_run (by decide +kernel)

def box27924_10_gram30 : Tree 12 := .split 8 0x91739230327091b39783b173b7537031 1 7 (-79880722328987) box27924_10_gram31 box27924_10_gram34
private theorem box27924_10_gram30_checked : box27924_10_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram30_run box27924_10_gram30_left_eq box27924_10_gram30_right_eq box27924_10_gram31_checked box27924_10_gram34_checked

private def box27924_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram29_right.bind (run row27924Orientation.signs 7 0x928382733270b8979783b7537031))).map Grid.toRows)
private def box27924_10_gram35_run0 : Option (Grid 12) := box27924_10_gram35_run0Rows.map Grid.ofRows
private theorem box27924_10_gram35_run0_eq : (box27924_10_gram29_right.bind (run row27924Orientation.signs 7 0x928382733270b8979783b7537031)) = box27924_10_gram35_run0 := by decide +kernel

private theorem box27924_10_gram35_run : box27924_10_gram29_right.bind (run row27924Orientation.signs 7 0x928382733270b8979783b7537031) = box27924_10_gram35_run0 :=
  box27924_10_gram35_run0_eq

private def box27924_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram35_run0 0 0 1 7 (-79880722328987) false).map Grid.toRows)
private def box27924_10_gram35_left : Option (Grid 12) := box27924_10_gram35_leftRows.map Grid.ofRows
private theorem box27924_10_gram35_left_eq : splitChild? row27924Orientation.signs box27924_10_gram35_run0 0 0 1 7 (-79880722328987) false = box27924_10_gram35_left := by decide +kernel

private def box27924_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram35_run0 0 0 1 7 (-79880722328987) true).map Grid.toRows)
private def box27924_10_gram35_right : Option (Grid 12) := box27924_10_gram35_rightRows.map Grid.ofRows
private theorem box27924_10_gram35_right_eq : splitChild? row27924Orientation.signs box27924_10_gram35_run0 0 0 1 7 (-79880722328987) true = box27924_10_gram35_right := by decide +kernel

private def box27924_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram35_left.bind (run row27924Orientation.signs 32 0x92a1a291921021a9a2b6a174a793b273ba53a352b397a2b6ba84a574b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a784a184927352732173b7538471534132709083917381738073547143717031))).map Grid.toRows)
private def box27924_10_gram36_run0 : Option (Grid 12) := box27924_10_gram36_run0Rows.map Grid.ofRows
private theorem box27924_10_gram36_run0_eq : (box27924_10_gram35_left.bind (run row27924Orientation.signs 32 0x92a1a291921021a9a2b6a174a793b273ba53a352b397a2b6ba84a574b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a784a184927352732173b7538471534132709083917381738073547143717031)) = box27924_10_gram36_run0 := by decide +kernel

private def box27924_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram36_run0.bind (run row27924Orientation.signs 21 0x92a1a291921021a9a2b6a174a793b273ba53a352b397a2b6ba84a574b873b273ba53b753a352a791a281))).map Grid.toRows)
private def box27924_10_gram36_run32 : Option (Grid 12) := box27924_10_gram36_run32Rows.map Grid.ofRows
private theorem box27924_10_gram36_run32_eq : (box27924_10_gram36_run0.bind (run row27924Orientation.signs 21 0x92a1a291921021a9a2b6a174a793b273ba53a352b397a2b6ba84a574b873b273ba53b753a352a791a281)) = box27924_10_gram36_run32 := by decide +kernel

private theorem box27924_10_gram36_run : box27924_10_gram35_left.bind (run row27924Orientation.signs 53 0x92a1a291921021a9a2b6a174a793b273ba53a352b397a2b6ba84a574b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a784a184927352732173b7538471534132709083917381738073547143717031) = box27924_10_gram36_run32 :=
  run_from_eq row27924Orientation.signs 32 21 0x92a1a291921021a9a2b6a174a793b273ba53a352b397a2b6ba84a574b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a784a184927352732173b7538471534132709083917381738073547143717031 box27924_10_gram36_run0_eq (box27924_10_gram36_run32_eq)

def box27924_10_gram36 : Tree 12 := .close 53 0x92a1a291921021a9a2b6a174a793b273ba53a352b397a2b6ba84a574b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a784a184927352732173b7538471534132709083917381738073547143717031
private theorem box27924_10_gram36_checked : box27924_10_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram36_run (by decide +kernel)

private def box27924_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram35_right.bind (run row27924Orientation.signs 32 0x92a1a291921021a9a2b6a174a793b273ba53b753a352a281a2b6a574a174a793b273ba53a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a1749273827352732173b753a79153413270a1849083917381738073547143717031))).map Grid.toRows)
private def box27924_10_gram37_run0 : Option (Grid 12) := box27924_10_gram37_run0Rows.map Grid.ofRows
private theorem box27924_10_gram37_run0_eq : (box27924_10_gram35_right.bind (run row27924Orientation.signs 32 0x92a1a291921021a9a2b6a174a793b273ba53b753a352a281a2b6a574a174a793b273ba53a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a1749273827352732173b753a79153413270a1849083917381738073547143717031)) = box27924_10_gram37_run0 := by decide +kernel

private def box27924_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram37_run0.bind (run row27924Orientation.signs 32 0x92a1a291921021a9a2b6a174a793b273ba53b753a352a281a2b6a574a174a793b273ba53a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397))).map Grid.toRows)
private def box27924_10_gram37_run32 : Option (Grid 12) := box27924_10_gram37_run32Rows.map Grid.ofRows
private theorem box27924_10_gram37_run32_eq : (box27924_10_gram37_run0.bind (run row27924Orientation.signs 32 0x92a1a291921021a9a2b6a174a793b273ba53b753a352a281a2b6a574a174a793b273ba53a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397)) = box27924_10_gram37_run32 := by decide +kernel

private theorem box27924_10_gram37_run : box27924_10_gram35_right.bind (run row27924Orientation.signs 64 0x92a1a291921021a9a2b6a174a793b273ba53b753a352a281a2b6a574a174a793b273ba53a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a1749273827352732173b753a79153413270a1849083917381738073547143717031) = box27924_10_gram37_run32 :=
  run_from_eq row27924Orientation.signs 32 32 0x92a1a291921021a9a2b6a174a793b273ba53b753a352a281a2b6a574a174a793b273ba53a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a1749273827352732173b753a79153413270a1849083917381738073547143717031 box27924_10_gram37_run0_eq (box27924_10_gram37_run32_eq)

def box27924_10_gram37 : Tree 12 := .close 64 0x92a1a291921021a9a2b6a174a793b273ba53b753a352a281a2b6a574a174a793b273ba53a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397a2b6b475a574a174b273ba53b753a352a791b397a574a174b753a791b397a1749273827352732173b753a79153413270a1849083917381738073547143717031
private theorem box27924_10_gram37_checked : box27924_10_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram37_run (by decide +kernel)

def box27924_10_gram35 : Tree 12 := .split 7 0x928382733270b8979783b7537031 1 7 (-79880722328987) box27924_10_gram36 box27924_10_gram37
private theorem box27924_10_gram35_checked : box27924_10_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram35_run box27924_10_gram35_left_eq box27924_10_gram35_right_eq box27924_10_gram36_checked box27924_10_gram37_checked

def box27924_10_gram29 : Tree 12 := .split 2 0x43755471 3 7 (43360718119471) box27924_10_gram30 box27924_10_gram35
private theorem box27924_10_gram29_checked : box27924_10_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram29_run box27924_10_gram29_left_eq box27924_10_gram29_right_eq box27924_10_gram30_checked box27924_10_gram35_checked

def box27924_10_gram17 : Tree 12 := .split 0 0x0 1 7 (-90975723021934) box27924_10_gram18 box27924_10_gram29
theorem box27924_10_gram17_checked : box27924_10_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram17_run box27924_10_gram17_left_eq box27924_10_gram17_right_eq box27924_10_gram18_checked box27924_10_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
