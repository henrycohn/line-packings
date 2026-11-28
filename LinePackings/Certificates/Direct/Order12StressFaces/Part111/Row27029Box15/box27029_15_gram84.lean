module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram83_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5))).map Grid.toRows)
private def box27029_15_gram84_run0 : Option (Grid 12) := box27029_15_gram84_run0Rows.map Grid.ofRows
private theorem box27029_15_gram84_run0_eq : (box27029_15_gram83_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5)) = box27029_15_gram84_run0 := by decide +kernel

private theorem box27029_15_gram84_run : box27029_15_gram83_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5) = box27029_15_gram84_run0 :=
  box27029_15_gram84_run0_eq

private def box27029_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram84_run0 0 0 1 11 (149579091113563) false).map Grid.toRows)
private def box27029_15_gram84_left : Option (Grid 12) := box27029_15_gram84_leftRows.map Grid.ofRows
private theorem box27029_15_gram84_left_eq : splitChild? row27029Orientation.signs box27029_15_gram84_run0 0 0 1 11 (149579091113563) false = box27029_15_gram84_left := by decide +kernel

private def box27029_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram84_run0 0 0 1 11 (149579091113563) true).map Grid.toRows)
private def box27029_15_gram84_right : Option (Grid 12) := box27029_15_gram84_rightRows.map Grid.ofRows
private theorem box27029_15_gram84_right_eq : splitChild? row27029Orientation.signs box27029_15_gram84_run0 0 0 1 11 (149579091113563) true = box27029_15_gram84_right := by decide +kernel

private def box27029_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram84_left.bind (run row27029Orientation.signs 6 0x541050b1a051a1b5b043b431))).map Grid.toRows)
private def box27029_15_gram85_run0 : Option (Grid 12) := box27029_15_gram85_run0Rows.map Grid.ofRows
private theorem box27029_15_gram85_run0_eq : (box27029_15_gram84_left.bind (run row27029Orientation.signs 6 0x541050b1a051a1b5b043b431)) = box27029_15_gram85_run0 := by decide +kernel

private theorem box27029_15_gram85_run : box27029_15_gram84_left.bind (run row27029Orientation.signs 6 0x541050b1a051a1b5b043b431) = box27029_15_gram85_run0 :=
  box27029_15_gram85_run0_eq

private def box27029_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram85_run0 0 0 3 11 (-62292204838178) false).map Grid.toRows)
private def box27029_15_gram85_left : Option (Grid 12) := box27029_15_gram85_leftRows.map Grid.ofRows
private theorem box27029_15_gram85_left_eq : splitChild? row27029Orientation.signs box27029_15_gram85_run0 0 0 3 11 (-62292204838178) false = box27029_15_gram85_left := by decide +kernel

private def box27029_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram85_run0 0 0 3 11 (-62292204838178) true).map Grid.toRows)
private def box27029_15_gram85_right : Option (Grid 12) := box27029_15_gram85_rightRows.map Grid.ofRows
private theorem box27029_15_gram85_right_eq : splitChild? row27029Orientation.signs box27029_15_gram85_run0 0 0 3 11 (-62292204838178) true = box27029_15_gram85_right := by decide +kernel

private def box27029_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram85_left.bind (run row27029Orientation.signs 30 0x40bab4a7ba75b783a07273417041743174ba73b871b5ba75a4b3b783a253325074a573a5a3b4a4b3b451a341a4b054b0a3b873b8b04350b1b431b031))).map Grid.toRows)
private def box27029_15_gram86_run0 : Option (Grid 12) := box27029_15_gram86_run0Rows.map Grid.ofRows
private theorem box27029_15_gram86_run0_eq : (box27029_15_gram85_left.bind (run row27029Orientation.signs 30 0x40bab4a7ba75b783a07273417041743174ba73b871b5ba75a4b3b783a253325074a573a5a3b4a4b3b451a341a4b054b0a3b873b8b04350b1b431b031)) = box27029_15_gram86_run0 := by decide +kernel

private theorem box27029_15_gram86_run : box27029_15_gram85_left.bind (run row27029Orientation.signs 30 0x40bab4a7ba75b783a07273417041743174ba73b871b5ba75a4b3b783a253325074a573a5a3b4a4b3b451a341a4b054b0a3b873b8b04350b1b431b031) = box27029_15_gram86_run0 :=
  box27029_15_gram86_run0_eq

def box27029_15_gram86 : Tree 12 := .close 30 0x40bab4a7ba75b783a07273417041743174ba73b871b5ba75a4b3b783a253325074a573a5a3b4a4b3b451a341a4b054b0a3b873b8b04350b1b431b031
private theorem box27029_15_gram86_checked : box27029_15_gram86.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram86_run (by decide +kernel)

private def box27029_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram85_right.bind (run row27029Orientation.signs 7 0xa341a4b354b3b451a4b0a3b8b431))).map Grid.toRows)
private def box27029_15_gram87_run0 : Option (Grid 12) := box27029_15_gram87_run0Rows.map Grid.ofRows
private theorem box27029_15_gram87_run0_eq : (box27029_15_gram85_right.bind (run row27029Orientation.signs 7 0xa341a4b354b3b451a4b0a3b8b431)) = box27029_15_gram87_run0 := by decide +kernel

private theorem box27029_15_gram87_run : box27029_15_gram85_right.bind (run row27029Orientation.signs 7 0xa341a4b354b3b451a4b0a3b8b431) = box27029_15_gram87_run0 :=
  box27029_15_gram87_run0_eq

private def box27029_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram87_run0 0 0 1 11 (139559130024250) false).map Grid.toRows)
private def box27029_15_gram87_left : Option (Grid 12) := box27029_15_gram87_leftRows.map Grid.ofRows
private theorem box27029_15_gram87_left_eq : splitChild? row27029Orientation.signs box27029_15_gram87_run0 0 0 1 11 (139559130024250) false = box27029_15_gram87_left := by decide +kernel

private def box27029_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram87_run0 0 0 1 11 (139559130024250) true).map Grid.toRows)
private def box27029_15_gram87_right : Option (Grid 12) := box27029_15_gram87_rightRows.map Grid.ofRows
private theorem box27029_15_gram87_right_eq : splitChild? row27029Orientation.signs box27029_15_gram87_run0 0 0 1 11 (139559130024250) true = box27029_15_gram87_right := by decide +kernel

private def box27029_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram87_left.bind (run row27029Orientation.signs 32 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253a0727031b4a052a773a5ba75a3b4b783a253a0727031325052a773a5ba75a3b4b783a25350b1b45132505410a3b852a773a5ba75a3b4b783a253b05350b163b852a773a5ba75a3b4b783a253b05376b150b18671b4513250541073b871b573a5ba75a3b4b783b05350b1b451541073a5a3b4a4b3b053b04350b1b451b431b031))).map Grid.toRows)
private def box27029_15_gram88_run0 : Option (Grid 12) := box27029_15_gram88_run0Rows.map Grid.ofRows
private theorem box27029_15_gram88_run0_eq : (box27029_15_gram87_left.bind (run row27029Orientation.signs 32 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253a0727031b4a052a773a5ba75a3b4b783a253a0727031325052a773a5ba75a3b4b783a25350b1b45132505410a3b852a773a5ba75a3b4b783a253b05350b163b852a773a5ba75a3b4b783a253b05376b150b18671b4513250541073b871b573a5ba75a3b4b783b05350b1b451541073a5a3b4a4b3b053b04350b1b451b431b031)) = box27029_15_gram88_run0 := by decide +kernel

private def box27029_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram88_run0.bind (run row27029Orientation.signs 32 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253a0727031b4a052a773a5ba75a3b4b783a253a0727031325052a773a5ba75a3b4b783a25350b1b45132505410a3b852a773a5ba75a3b4b783a253b05350b163b8))).map Grid.toRows)
private def box27029_15_gram88_run32 : Option (Grid 12) := box27029_15_gram88_run32Rows.map Grid.ofRows
private theorem box27029_15_gram88_run32_eq : (box27029_15_gram88_run0.bind (run row27029Orientation.signs 32 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253a0727031b4a052a773a5ba75a3b4b783a253a0727031325052a773a5ba75a3b4b783a25350b1b45132505410a3b852a773a5ba75a3b4b783a253b05350b163b8)) = box27029_15_gram88_run32 := by decide +kernel

private def box27029_15_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram88_run32.bind (run row27029Orientation.signs 32 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253))).map Grid.toRows)
private def box27029_15_gram88_run64 : Option (Grid 12) := box27029_15_gram88_run64Rows.map Grid.ofRows
private theorem box27029_15_gram88_run64_eq : (box27029_15_gram88_run32.bind (run row27029Orientation.signs 32 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253)) = box27029_15_gram88_run64 := by decide +kernel

private def box27029_15_gram88_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram88_run64.bind (run row27029Orientation.signs 25 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253))).map Grid.toRows)
private def box27029_15_gram88_run96 : Option (Grid 12) := box27029_15_gram88_run96Rows.map Grid.ofRows
private theorem box27029_15_gram88_run96_eq : (box27029_15_gram88_run64.bind (run row27029Orientation.signs 25 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253)) = box27029_15_gram88_run96 := by decide +kernel

private theorem box27029_15_gram88_run : box27029_15_gram87_left.bind (run row27029Orientation.signs 121 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253a0727031b4a052a773a5ba75a3b4b783a253a0727031325052a773a5ba75a3b4b783a25350b1b45132505410a3b852a773a5ba75a3b4b783a253b05350b163b852a773a5ba75a3b4b783a253b05376b150b18671b4513250541073b871b573a5ba75a3b4b783b05350b1b451541073a5a3b4a4b3b053b04350b1b451b431b031) = box27029_15_gram88_run96 :=
  run_from_eq row27029Orientation.signs 32 89 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253a0727031b4a052a773a5ba75a3b4b783a253a0727031325052a773a5ba75a3b4b783a25350b1b45132505410a3b852a773a5ba75a3b4b783a253b05350b163b852a773a5ba75a3b4b783a253b05376b150b18671b4513250541073b871b573a5ba75a3b4b783b05350b1b451541073a5a3b4a4b3b053b04350b1b451b431b031 box27029_15_gram88_run0_eq (run_from_eq row27029Orientation.signs 32 57 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253a0727031b4a052a773a5ba75a3b4b783a253a0727031325052a773a5ba75a3b4b783a25350b1b45132505410a3b852a773a5ba75a3b4b783a253b05350b163b8 box27029_15_gram88_run32_eq (run_from_eq row27029Orientation.signs 32 25 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253 box27029_15_gram88_run64_eq (box27029_15_gram88_run96_eq)))

private def box27029_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram88_run96 0 0 3 11 (-56889566024082) false).map Grid.toRows)
private def box27029_15_gram88_left : Option (Grid 12) := box27029_15_gram88_leftRows.map Grid.ofRows
private theorem box27029_15_gram88_left_eq : splitChild? row27029Orientation.signs box27029_15_gram88_run96 0 0 3 11 (-56889566024082) false = box27029_15_gram88_left := by decide +kernel

private def box27029_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram88_run96 0 0 3 11 (-56889566024082) true).map Grid.toRows)
private def box27029_15_gram88_right : Option (Grid 12) := box27029_15_gram88_rightRows.map Grid.ofRows
private theorem box27029_15_gram88_right_eq : splitChild? row27029Orientation.signs box27029_15_gram88_run96 0 0 3 11 (-56889566024082) true = box27029_15_gram88_right := by decide +kernel

private def box27029_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram88_left.bind (run row27029Orientation.signs 8 0xa57373b853b885a7a3b4a8b3b431b4a0))).map Grid.toRows)
private def box27029_15_gram89_run0 : Option (Grid 12) := box27029_15_gram89_run0Rows.map Grid.ofRows
private theorem box27029_15_gram89_run0_eq : (box27029_15_gram88_left.bind (run row27029Orientation.signs 8 0xa57373b853b885a7a3b4a8b3b431b4a0)) = box27029_15_gram89_run0 := by decide +kernel

private theorem box27029_15_gram89_run : box27029_15_gram88_left.bind (run row27029Orientation.signs 8 0xa57373b853b885a7a3b4a8b3b431b4a0) = box27029_15_gram89_run0 :=
  box27029_15_gram89_run0_eq

def box27029_15_gram89 : Tree 12 := .close 8 0xa57373b853b885a7a3b4a8b3b431b4a0
private theorem box27029_15_gram89_checked : box27029_15_gram89.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram89_run (by decide +kernel)

private def box27029_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram88_right.bind (run row27029Orientation.signs 30 0x42b6b25342b0b4a0325064a942a953b885a7ba75a0b4a8b3a6b3b0a3b783b2736372a07270417031325074ba74a573a5a3b4a4b353b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram90_run0 : Option (Grid 12) := box27029_15_gram90_run0Rows.map Grid.ofRows
private theorem box27029_15_gram90_run0_eq : (box27029_15_gram88_right.bind (run row27029Orientation.signs 30 0x42b6b25342b0b4a0325064a942a953b885a7ba75a0b4a8b3a6b3b0a3b783b2736372a07270417031325074ba74a573a5a3b4a4b353b150b1b431b031)) = box27029_15_gram90_run0 := by decide +kernel

private theorem box27029_15_gram90_run : box27029_15_gram88_right.bind (run row27029Orientation.signs 30 0x42b6b25342b0b4a0325064a942a953b885a7ba75a0b4a8b3a6b3b0a3b783b2736372a07270417031325074ba74a573a5a3b4a4b353b150b1b431b031) = box27029_15_gram90_run0 :=
  box27029_15_gram90_run0_eq

def box27029_15_gram90 : Tree 12 := .close 30 0x42b6b25342b0b4a0325064a942a953b885a7ba75a0b4a8b3a6b3b0a3b783b2736372a07270417031325074ba74a573a5a3b4a4b353b150b1b431b031
private theorem box27029_15_gram90_checked : box27029_15_gram90.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram90_run (by decide +kernel)

def box27029_15_gram88 : Tree 12 := .split 121 0x85baa3b8ba75a3b4a8b3b783a0727031b4a073a5ba75a3b4b783a253b043a0727031b4a0325052a773a5ba75a3b4b783a253a07250b17031b4a0325052a773a5ba75a3b4b783a253b043a07250b17031b4a052a773a5ba75a3b4b783a253b043a0727031b4a052a773a5ba75a3b4b783a253a0727031b4a052a773a5ba75a3b4b783a253a0727031325052a773a5ba75a3b4b783a25350b1b45132505410a3b852a773a5ba75a3b4b783a253b05350b163b852a773a5ba75a3b4b783a253b05376b150b18671b4513250541073b871b573a5ba75a3b4b783b05350b1b451541073a5a3b4a4b3b053b04350b1b451b431b031 3 11 (-56889566024082) box27029_15_gram89 box27029_15_gram90
private theorem box27029_15_gram88_checked : box27029_15_gram88.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram88_run box27029_15_gram88_left_eq box27029_15_gram88_right_eq box27029_15_gram89_checked box27029_15_gram90_checked

private def box27029_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram87_right.bind (run row27029Orientation.signs 32 0x80a4a8b3a4b384b380a38043a07284b17031b4a0a34073b871b5ba75a4b384b3b783a253a072b4517031a2b0325073b871b570b573a5b275a3b4a0b454b150b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_15_gram91_run0 : Option (Grid 12) := box27029_15_gram91_run0Rows.map Grid.ofRows
private theorem box27029_15_gram91_run0_eq : (box27029_15_gram87_right.bind (run row27029Orientation.signs 32 0x80a4a8b3a4b384b380a38043a07284b17031b4a0a34073b871b5ba75a4b384b3b783a253a072b4517031a2b0325073b871b570b573a5b275a3b4a0b454b150b1b781b451b051b431b031)) = box27029_15_gram91_run0 := by decide +kernel

private def box27029_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram91_run0.bind (run row27029Orientation.signs 5 0x80a4a8b3a4b384b380a3))).map Grid.toRows)
private def box27029_15_gram91_run32 : Option (Grid 12) := box27029_15_gram91_run32Rows.map Grid.ofRows
private theorem box27029_15_gram91_run32_eq : (box27029_15_gram91_run0.bind (run row27029Orientation.signs 5 0x80a4a8b3a4b384b380a3)) = box27029_15_gram91_run32 := by decide +kernel

private theorem box27029_15_gram91_run : box27029_15_gram87_right.bind (run row27029Orientation.signs 37 0x80a4a8b3a4b384b380a38043a07284b17031b4a0a34073b871b5ba75a4b384b3b783a253a072b4517031a2b0325073b871b570b573a5b275a3b4a0b454b150b1b781b451b051b431b031) = box27029_15_gram91_run32 :=
  run_from_eq row27029Orientation.signs 32 5 0x80a4a8b3a4b384b380a38043a07284b17031b4a0a34073b871b5ba75a4b384b3b783a253a072b4517031a2b0325073b871b570b573a5b275a3b4a0b454b150b1b781b451b051b431b031 box27029_15_gram91_run0_eq (box27029_15_gram91_run32_eq)

def box27029_15_gram91 : Tree 12 := .close 37 0x80a4a8b3a4b384b380a38043a07284b17031b4a0a34073b871b5ba75a4b384b3b783a253a072b4517031a2b0325073b871b570b573a5b275a3b4a0b454b150b1b781b451b051b431b031
private theorem box27029_15_gram91_checked : box27029_15_gram91.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram91_run (by decide +kernel)

def box27029_15_gram87 : Tree 12 := .split 7 0xa341a4b354b3b451a4b0a3b8b431 1 11 (139559130024250) box27029_15_gram88 box27029_15_gram91
private theorem box27029_15_gram87_checked : box27029_15_gram87.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram87_run box27029_15_gram87_left_eq box27029_15_gram87_right_eq box27029_15_gram88_checked box27029_15_gram91_checked

def box27029_15_gram85 : Tree 12 := .split 6 0x541050b1a051a1b5b043b431 3 11 (-62292204838178) box27029_15_gram86 box27029_15_gram87
private theorem box27029_15_gram85_checked : box27029_15_gram85.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram84_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram85_run box27029_15_gram85_left_eq box27029_15_gram85_right_eq box27029_15_gram86_checked box27029_15_gram87_checked

private def box27029_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram84_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_15_gram92_run0 : Option (Grid 12) := box27029_15_gram92_run0Rows.map Grid.ofRows
private theorem box27029_15_gram92_run0_eq : (box27029_15_gram84_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_15_gram92_run0 := by decide +kernel

private theorem box27029_15_gram92_run : box27029_15_gram84_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_15_gram92_run0 :=
  box27029_15_gram92_run0_eq

def box27029_15_gram92 : Tree 12 := .close 1 0xb031
private theorem box27029_15_gram92_checked : box27029_15_gram92.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram92_run (by decide +kernel)

def box27029_15_gram84 : Tree 12 := .split 4 0xa053a3b873b8a3b5 1 11 (149579091113563) box27029_15_gram85 box27029_15_gram92
theorem box27029_15_gram84_checked : box27029_15_gram84.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram84_run box27029_15_gram84_left_eq box27029_15_gram84_right_eq box27029_15_gram85_checked box27029_15_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
