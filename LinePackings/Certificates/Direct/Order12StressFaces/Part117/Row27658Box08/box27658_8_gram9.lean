module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram8_left.bind (run row27658Orientation.signs 13 0x6132502132106172763221303210213082713271807132707310))).map Grid.toRows)
private def box27658_8_gram9_run0 : Option (Grid 12) := box27658_8_gram9_run0Rows.map Grid.ofRows
private theorem box27658_8_gram9_run0_eq : (box27658_8_gram8_left.bind (run row27658Orientation.signs 13 0x6132502132106172763221303210213082713271807132707310)) = box27658_8_gram9_run0 := by decide +kernel

private theorem box27658_8_gram9_run : box27658_8_gram8_left.bind (run row27658Orientation.signs 13 0x6132502132106172763221303210213082713271807132707310) = box27658_8_gram9_run0 :=
  box27658_8_gram9_run0_eq

private def box27658_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram9_run0 0 0 0 7 (66538557062295) false).map Grid.toRows)
private def box27658_8_gram9_left : Option (Grid 12) := box27658_8_gram9_leftRows.map Grid.ofRows
private theorem box27658_8_gram9_left_eq : splitChild? row27658Orientation.signs box27658_8_gram9_run0 0 0 0 7 (66538557062295) false = box27658_8_gram9_left := by decide +kernel

private def box27658_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram9_run0 0 0 0 7 (66538557062295) true).map Grid.toRows)
private def box27658_8_gram9_right : Option (Grid 12) := box27658_8_gram9_rightRows.map Grid.ofRows
private theorem box27658_8_gram9_right_eq : splitChild? row27658Orientation.signs box27658_8_gram9_run0 0 0 0 7 (66538557062295) true = box27658_8_gram9_right := by decide +kernel

private def box27658_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram9_left.bind (run row27658Orientation.signs 32 0x65bab621b193b2819170b384b1939073437091709740b5409540b287b384b08490734031b79097404310b08490735073a05240514031532143709740b08352739173617390738073507354714371403153214370974071307310))).map Grid.toRows)
private def box27658_8_gram10_run0 : Option (Grid 12) := box27658_8_gram10_run0Rows.map Grid.ofRows
private theorem box27658_8_gram10_run0_eq : (box27658_8_gram9_left.bind (run row27658Orientation.signs 32 0x65bab621b193b2819170b384b1939073437091709740b5409540b287b384b08490734031b79097404310b08490735073a05240514031532143709740b08352739173617390738073507354714371403153214370974071307310)) = box27658_8_gram10_run0 := by decide +kernel

private def box27658_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram10_run0.bind (run row27658Orientation.signs 13 0x65bab621b193b2819170b384b1939073437091709740b5409540))).map Grid.toRows)
private def box27658_8_gram10_run32 : Option (Grid 12) := box27658_8_gram10_run32Rows.map Grid.ofRows
private theorem box27658_8_gram10_run32_eq : (box27658_8_gram10_run0.bind (run row27658Orientation.signs 13 0x65bab621b193b2819170b384b1939073437091709740b5409540)) = box27658_8_gram10_run32 := by decide +kernel

private theorem box27658_8_gram10_run : box27658_8_gram9_left.bind (run row27658Orientation.signs 45 0x65bab621b193b2819170b384b1939073437091709740b5409540b287b384b08490734031b79097404310b08490735073a05240514031532143709740b08352739173617390738073507354714371403153214370974071307310) = box27658_8_gram10_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x65bab621b193b2819170b384b1939073437091709740b5409540b287b384b08490734031b79097404310b08490735073a05240514031532143709740b08352739173617390738073507354714371403153214370974071307310 box27658_8_gram10_run0_eq (box27658_8_gram10_run32_eq)

private def box27658_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram10_run32 0 0 0 7 (59153969951594) false).map Grid.toRows)
private def box27658_8_gram10_left : Option (Grid 12) := box27658_8_gram10_leftRows.map Grid.ofRows
private theorem box27658_8_gram10_left_eq : splitChild? row27658Orientation.signs box27658_8_gram10_run32 0 0 0 7 (59153969951594) false = box27658_8_gram10_left := by decide +kernel

private def box27658_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram10_run32 0 0 0 7 (59153969951594) true).map Grid.toRows)
private def box27658_8_gram10_right : Option (Grid 12) := box27658_8_gram10_rightRows.map Grid.ofRows
private theorem box27658_8_gram10_right_eq : splitChild? row27658Orientation.signs box27658_8_gram10_run32 0 0 0 7 (59153969951594) true = box27658_8_gram10_right := by decide +kernel

private def box27658_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram10_left.bind (run row27658Orientation.signs 32 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173a763a7537653a352763261325341b621a321b79043709740954065baa3b9a3976397b287a296b175b384b084b593b193957365735273917390737632405153414031b621b7908470437092709170a9509740954021306397b384b084b19395736173907380735073763261325471437153414031437032709170974071307310))).map Grid.toRows)
private def box27658_8_gram11_run0 : Option (Grid 12) := box27658_8_gram11_run0Rows.map Grid.ofRows
private theorem box27658_8_gram11_run0_eq : (box27658_8_gram10_left.bind (run row27658Orientation.signs 32 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173a763a7537653a352763261325341b621a321b79043709740954065baa3b9a3976397b287a296b175b384b084b593b193957365735273917390737632405153414031b621b7908470437092709170a9509740954021306397b384b084b19395736173907380735073763261325471437153414031437032709170974071307310)) = box27658_8_gram11_run0 := by decide +kernel

private def box27658_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram11_run0.bind (run row27658Orientation.signs 32 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173a763a7537653a352763261325341b621a321b79043709740954065baa3b9a3976397b287a296b175b384b084b593b19395736573527391739073763240515341))).map Grid.toRows)
private def box27658_8_gram11_run32 : Option (Grid 12) := box27658_8_gram11_run32Rows.map Grid.ofRows
private theorem box27658_8_gram11_run32_eq : (box27658_8_gram11_run0.bind (run row27658Orientation.signs 32 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173a763a7537653a352763261325341b621a321b79043709740954065baa3b9a3976397b287a296b175b384b084b593b19395736573527391739073763240515341)) = box27658_8_gram11_run32 := by decide +kernel

private def box27658_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram11_run32.bind (run row27658Orientation.signs 16 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173))).map Grid.toRows)
private def box27658_8_gram11_run64 : Option (Grid 12) := box27658_8_gram11_run64Rows.map Grid.ofRows
private theorem box27658_8_gram11_run64_eq : (box27658_8_gram11_run32.bind (run row27658Orientation.signs 16 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173)) = box27658_8_gram11_run64 := by decide +kernel

private theorem box27658_8_gram11_run : box27658_8_gram10_left.bind (run row27658Orientation.signs 80 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173a763a7537653a352763261325341b621a321b79043709740954065baa3b9a3976397b287a296b175b384b084b593b193957365735273917390737632405153414031b621b7908470437092709170a9509740954021306397b384b084b19395736173907380735073763261325471437153414031437032709170974071307310) = box27658_8_gram11_run64 :=
  run_from_eq row27658Orientation.signs 32 48 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173a763a7537653a352763261325341b621a321b79043709740954065baa3b9a3976397b287a296b175b384b084b593b193957365735273917390737632405153414031b621b7908470437092709170a9509740954021306397b384b084b19395736173907380735073763261325471437153414031437032709170974071307310 box27658_8_gram11_run0_eq (run_from_eq row27658Orientation.signs 32 16 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173a763a7537653a352763261325341b621a321b79043709740954065baa3b9a3976397b287a296b175b384b084b593b19395736573527391739073763240515341 box27658_8_gram11_run32_eq (box27658_8_gram11_run64_eq))

def box27658_8_gram11 : Tree 12 := .close 80 0xa162a15261526132a2b1b281a26165ba61bab1a76397a796b6a5a975a1756173a763a7537653a352763261325341b621a321b79043709740954065baa3b9a3976397b287a296b175b384b084b593b193957365735273917390737632405153414031b621b7908470437092709170a9509740954021306397b384b084b19395736173907380735073763261325471437153414031437032709170974071307310
private theorem box27658_8_gram11_checked : box27658_8_gram11.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram11_run (by decide +kernel)

private def box27658_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram10_right.bind (run row27658Orientation.signs 32 0xb386b376b6a586b4b593b683657364536472b3527632b281b261425153418621b790b590b49084709540213065ba6397b6a5b084b593b193957365738273527391736173907380735073763261325471437150715341403143703270974071307310))).map Grid.toRows)
private def box27658_8_gram12_run0 : Option (Grid 12) := box27658_8_gram12_run0Rows.map Grid.ofRows
private theorem box27658_8_gram12_run0_eq : (box27658_8_gram10_right.bind (run row27658Orientation.signs 32 0xb386b376b6a586b4b593b683657364536472b3527632b281b261425153418621b790b590b49084709540213065ba6397b6a5b084b593b193957365738273527391736173907380735073763261325471437150715341403143703270974071307310)) = box27658_8_gram12_run0 := by decide +kernel

private def box27658_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram12_run0.bind (run row27658Orientation.signs 17 0xb386b376b6a586b4b593b683657364536472b3527632b281b261425153418621b790))).map Grid.toRows)
private def box27658_8_gram12_run32 : Option (Grid 12) := box27658_8_gram12_run32Rows.map Grid.ofRows
private theorem box27658_8_gram12_run32_eq : (box27658_8_gram12_run0.bind (run row27658Orientation.signs 17 0xb386b376b6a586b4b593b683657364536472b3527632b281b261425153418621b790)) = box27658_8_gram12_run32 := by decide +kernel

private theorem box27658_8_gram12_run : box27658_8_gram10_right.bind (run row27658Orientation.signs 49 0xb386b376b6a586b4b593b683657364536472b3527632b281b261425153418621b790b590b49084709540213065ba6397b6a5b084b593b193957365738273527391736173907380735073763261325471437150715341403143703270974071307310) = box27658_8_gram12_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0xb386b376b6a586b4b593b683657364536472b3527632b281b261425153418621b790b590b49084709540213065ba6397b6a5b084b593b193957365738273527391736173907380735073763261325471437150715341403143703270974071307310 box27658_8_gram12_run0_eq (box27658_8_gram12_run32_eq)

def box27658_8_gram12 : Tree 12 := .close 49 0xb386b376b6a586b4b593b683657364536472b3527632b281b261425153418621b790b590b49084709540213065ba6397b6a5b084b593b193957365738273527391736173907380735073763261325471437150715341403143703270974071307310
private theorem box27658_8_gram12_checked : box27658_8_gram12.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram12_run (by decide +kernel)

def box27658_8_gram10 : Tree 12 := .split 45 0x65bab621b193b2819170b384b1939073437091709740b5409540b287b384b08490734031b79097404310b08490735073a05240514031532143709740b08352739173617390738073507354714371403153214370974071307310 0 7 (59153969951594) box27658_8_gram11 box27658_8_gram12
private theorem box27658_8_gram10_checked : box27658_8_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram10_run box27658_8_gram10_left_eq box27658_8_gram10_right_eq box27658_8_gram11_checked box27658_8_gram12_checked

private def box27658_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram9_right.bind (run row27658Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27658_8_gram13_run0 : Option (Grid 12) := box27658_8_gram13_run0Rows.map Grid.ofRows
private theorem box27658_8_gram13_run0_eq : (box27658_8_gram9_right.bind (run row27658Orientation.signs 1 0x7310)) = box27658_8_gram13_run0 := by decide +kernel

private theorem box27658_8_gram13_run : box27658_8_gram9_right.bind (run row27658Orientation.signs 1 0x7310) = box27658_8_gram13_run0 :=
  box27658_8_gram13_run0_eq

def box27658_8_gram13 : Tree 12 := .close 1 0x7310
private theorem box27658_8_gram13_checked : box27658_8_gram13.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram13_run (by decide +kernel)

def box27658_8_gram9 : Tree 12 := .split 13 0x6132502132106172763221303210213082713271807132707310 0 7 (66538557062295) box27658_8_gram10 box27658_8_gram13
theorem box27658_8_gram9_checked : box27658_8_gram9.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram9_run box27658_8_gram9_left_eq box27658_8_gram9_right_eq box27658_8_gram10_checked box27658_8_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
