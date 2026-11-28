module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

/-! # Gram checks for row 27970 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram10_right.bind (run row27970Orientation.signs 3 0x75b4b781b451))).map Grid.toRows)
private def box27970_6_gram24_run0 : Option (Grid 12) := box27970_6_gram24_run0Rows.map Grid.ofRows
private theorem box27970_6_gram24_run0_eq : (box27970_6_gram10_right.bind (run row27970Orientation.signs 3 0x75b4b781b451)) = box27970_6_gram24_run0 := by decide +kernel

private theorem box27970_6_gram24_run : box27970_6_gram10_right.bind (run row27970Orientation.signs 3 0x75b4b781b451) = box27970_6_gram24_run0 :=
  box27970_6_gram24_run0_eq

private def box27970_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram24_run0 0 0 3 11 (-136507749586644) false).map Grid.toRows)
private def box27970_6_gram24_left : Option (Grid 12) := box27970_6_gram24_leftRows.map Grid.ofRows
private theorem box27970_6_gram24_left_eq : splitChild? row27970Orientation.signs box27970_6_gram24_run0 0 0 3 11 (-136507749586644) false = box27970_6_gram24_left := by decide +kernel

private def box27970_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram24_run0 0 0 3 11 (-136507749586644) true).map Grid.toRows)
private def box27970_6_gram24_right : Option (Grid 12) := box27970_6_gram24_rightRows.map Grid.ofRows
private theorem box27970_6_gram24_right_eq : splitChild? row27970Orientation.signs box27970_6_gram24_run0 0 0 3 11 (-136507749586644) true = box27970_6_gram24_right := by decide +kernel

private def box27970_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram24_left.bind (run row27970Orientation.signs 11 0x94b073b843b8b08384b180918193918397b898b391b3))).map Grid.toRows)
private def box27970_6_gram25_run0 : Option (Grid 12) := box27970_6_gram25_run0Rows.map Grid.ofRows
private theorem box27970_6_gram25_run0_eq : (box27970_6_gram24_left.bind (run row27970Orientation.signs 11 0x94b073b843b8b08384b180918193918397b898b391b3)) = box27970_6_gram25_run0 := by decide +kernel

private theorem box27970_6_gram25_run : box27970_6_gram24_left.bind (run row27970Orientation.signs 11 0x94b073b843b8b08384b180918193918397b898b391b3) = box27970_6_gram25_run0 :=
  box27970_6_gram25_run0_eq

private def box27970_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram25_run0 0 0 1 11 (66178721184628) false).map Grid.toRows)
private def box27970_6_gram25_left : Option (Grid 12) := box27970_6_gram25_leftRows.map Grid.ofRows
private theorem box27970_6_gram25_left_eq : splitChild? row27970Orientation.signs box27970_6_gram25_run0 0 0 1 11 (66178721184628) false = box27970_6_gram25_left := by decide +kernel

private def box27970_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram25_run0 0 0 1 11 (66178721184628) true).map Grid.toRows)
private def box27970_6_gram25_right : Option (Grid 12) := box27970_6_gram25_rightRows.map Grid.ofRows
private theorem box27970_6_gram25_right_eq : splitChild? row27970Orientation.signs box27970_6_gram25_run0 0 0 1 11 (66178721184628) true = box27970_6_gram25_right := by decide +kernel

private def box27970_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram25_left.bind (run row27970Orientation.signs 32 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b341534194b0a3b963b943b896b475b463b4ba74b0835273a753a3b973b8ba7498b391b3819340b1a791b7819781b341534194b043b897a4a19498b391b381939183b08340b1a7919781b34194b043b897a4a19498b391b3b08360b243b180b140b1b34194b0a74043b875b470b4b274b083a05384b152b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram26_run0 : Option (Grid 12) := box27970_6_gram26_run0Rows.map Grid.ofRows
private theorem box27970_6_gram26_run0_eq : (box27970_6_gram25_left.bind (run row27970Orientation.signs 32 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b341534194b0a3b963b943b896b475b463b4ba74b0835273a753a3b973b8ba7498b391b3819340b1a791b7819781b341534194b043b897a4a19498b391b381939183b08340b1a7919781b34194b043b897a4a19498b391b3b08360b243b180b140b1b34194b0a74043b875b470b4b274b083a05384b152b180b150b140b1b781b451b031)) = box27970_6_gram26_run0 := by decide +kernel

private def box27970_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram26_run0.bind (run row27970Orientation.signs 32 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b341534194b0a3b963b943b896b475b463b4ba74b0835273a753a3b973b8ba7498b391b3819340b1a791b7819781b341534194b043b897a4a19498b391b381939183b083))).map Grid.toRows)
private def box27970_6_gram26_run32 : Option (Grid 12) := box27970_6_gram26_run32Rows.map Grid.ofRows
private theorem box27970_6_gram26_run32_eq : (box27970_6_gram26_run0.bind (run row27970Orientation.signs 32 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b341534194b0a3b963b943b896b475b463b4ba74b0835273a753a3b973b8ba7498b391b3819340b1a791b7819781b341534194b043b897a4a19498b391b381939183b083)) = box27970_6_gram26_run32 := by decide +kernel

private def box27970_6_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram26_run32.bind (run row27970Orientation.signs 32 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b3415341))).map Grid.toRows)
private def box27970_6_gram26_run64 : Option (Grid 12) := box27970_6_gram26_run64Rows.map Grid.ofRows
private theorem box27970_6_gram26_run64_eq : (box27970_6_gram26_run32.bind (run row27970Orientation.signs 32 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b3415341)) = box27970_6_gram26_run64 := by decide +kernel

private def box27970_6_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram26_run64.bind (run row27970Orientation.signs 32 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781))).map Grid.toRows)
private def box27970_6_gram26_run96 : Option (Grid 12) := box27970_6_gram26_run96Rows.map Grid.ofRows
private theorem box27970_6_gram26_run96_eq : (box27970_6_gram26_run64.bind (run row27970Orientation.signs 32 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781)) = box27970_6_gram26_run96 := by decide +kernel

private def box27970_6_gram26_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram26_run96.bind (run row27970Orientation.signs 30 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1))).map Grid.toRows)
private def box27970_6_gram26_run128 : Option (Grid 12) := box27970_6_gram26_run128Rows.map Grid.ofRows
private theorem box27970_6_gram26_run128_eq : (box27970_6_gram26_run96.bind (run row27970Orientation.signs 30 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1)) = box27970_6_gram26_run128 := by decide +kernel

private theorem box27970_6_gram26_run : box27970_6_gram25_left.bind (run row27970Orientation.signs 158 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b341534194b0a3b963b943b896b475b463b4ba74b0835273a753a3b973b8ba7498b391b3819340b1a791b7819781b341534194b043b897a4a19498b391b381939183b08340b1a7919781b34194b043b897a4a19498b391b3b08360b243b180b140b1b34194b0a74043b875b470b4b274b083a05384b152b180b150b140b1b781b451b031) = box27970_6_gram26_run128 :=
  run_from_eq row27970Orientation.signs 32 126 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b341534194b0a3b963b943b896b475b463b4ba74b0835273a753a3b973b8ba7498b391b3819340b1a791b7819781b341534194b043b897a4a19498b391b381939183b08340b1a7919781b34194b043b897a4a19498b391b3b08360b243b180b140b1b34194b0a74043b875b470b4b274b083a05384b152b180b150b140b1b781b451b031 box27970_6_gram26_run0_eq (run_from_eq row27970Orientation.signs 32 94 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b341534194b0a3b963b943b896b475b463b4ba74b0835273a753a3b973b8ba7498b391b3819340b1a791b7819781b341534194b043b897a4a19498b391b381939183b083 box27970_6_gram26_run32_eq (run_from_eq row27970Orientation.signs 32 62 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b3415341 box27970_6_gram26_run64_eq (run_from_eq row27970Orientation.signs 32 30 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781 box27970_6_gram26_run96_eq (box27970_6_gram26_run128_eq))))

def box27970_6_gram26 : Tree 12 := .close 158 0xa053a06260b150b1a2818271b051a3508230a130213053103210a3b932a661b5a1b461b480b4ba7465a364a350a3ba93a893a05360b2a062a8b164b1a2b1a79121303210a3b9b2a632a6a1b4ba74ba936083a25360b2a79197812130a3b963b9b2a632a696b4a1b497a4ba7498b391b361b3ba935273a253a7919781b341534194b0a1b0a3b963b973b843b896b475b463b497a4ba7481939183b083a753a053a06284b143b150b140b1b781a3b9ba7460835273a753a253b341534194b0a3b963b943b896b475b463b4ba74b0835273a753a3b973b8ba7498b391b3819340b1a791b7819781b341534194b043b897a4a19498b391b381939183b08340b1a7919781b34194b043b897a4a19498b391b3b08360b243b180b140b1b34194b0a74043b875b470b4b274b083a05384b152b180b150b140b1b781b451b031
private theorem box27970_6_gram26_checked : box27970_6_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram26_run (by decide +kernel)

private def box27970_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram25_right.bind (run row27970Orientation.signs 28 0x312021b6b2a632a6a39561b3a253534195b03250a3b963b943b896b463b4ba5494b352b3b083527375b153b143b180b150b1b451b341b031))).map Grid.toRows)
private def box27970_6_gram27_run0 : Option (Grid 12) := box27970_6_gram27_run0Rows.map Grid.ofRows
private theorem box27970_6_gram27_run0_eq : (box27970_6_gram25_right.bind (run row27970Orientation.signs 28 0x312021b6b2a632a6a39561b3a253534195b03250a3b963b943b896b463b4ba5494b352b3b083527375b153b143b180b150b1b451b341b031)) = box27970_6_gram27_run0 := by decide +kernel

private theorem box27970_6_gram27_run : box27970_6_gram25_right.bind (run row27970Orientation.signs 28 0x312021b6b2a632a6a39561b3a253534195b03250a3b963b943b896b463b4ba5494b352b3b083527375b153b143b180b150b1b451b341b031) = box27970_6_gram27_run0 :=
  box27970_6_gram27_run0_eq

def box27970_6_gram27 : Tree 12 := .close 28 0x312021b6b2a632a6a39561b3a253534195b03250a3b963b943b896b463b4ba5494b352b3b083527375b153b143b180b150b1b451b341b031
private theorem box27970_6_gram27_checked : box27970_6_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram27_run (by decide +kernel)

def box27970_6_gram25 : Tree 12 := .split 11 0x94b073b843b8b08384b180918193918397b898b391b3 1 11 (66178721184628) box27970_6_gram26 box27970_6_gram27
private theorem box27970_6_gram25_checked : box27970_6_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram25_run box27970_6_gram25_left_eq box27970_6_gram25_right_eq box27970_6_gram26_checked box27970_6_gram27_checked

private def box27970_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram24_right.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_6_gram28_run0 : Option (Grid 12) := box27970_6_gram28_run0Rows.map Grid.ofRows
private theorem box27970_6_gram28_run0_eq : (box27970_6_gram24_right.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_6_gram28_run0 := by decide +kernel

private theorem box27970_6_gram28_run : box27970_6_gram24_right.bind (run row27970Orientation.signs 1 0x98b3) = box27970_6_gram28_run0 :=
  box27970_6_gram28_run0_eq

private def box27970_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram28_run0 0 0 1 11 (66178721184628) false).map Grid.toRows)
private def box27970_6_gram28_left : Option (Grid 12) := box27970_6_gram28_leftRows.map Grid.ofRows
private theorem box27970_6_gram28_left_eq : splitChild? row27970Orientation.signs box27970_6_gram28_run0 0 0 1 11 (66178721184628) false = box27970_6_gram28_left := by decide +kernel

private def box27970_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram28_run0 0 0 1 11 (66178721184628) true).map Grid.toRows)
private def box27970_6_gram28_right : Option (Grid 12) := box27970_6_gram28_rightRows.map Grid.ofRows
private theorem box27970_6_gram28_right_eq : splitChild? row27970Orientation.signs box27970_6_gram28_run0 0 0 1 11 (66178721184628) true = box27970_6_gram28_right := by decide +kernel

private def box27970_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram28_left.bind (run row27970Orientation.signs 3 0xb08343b8b451))).map Grid.toRows)
private def box27970_6_gram29_run0 : Option (Grid 12) := box27970_6_gram29_run0Rows.map Grid.ofRows
private theorem box27970_6_gram29_run0_eq : (box27970_6_gram28_left.bind (run row27970Orientation.signs 3 0xb08343b8b451)) = box27970_6_gram29_run0 := by decide +kernel

private theorem box27970_6_gram29_run : box27970_6_gram28_left.bind (run row27970Orientation.signs 3 0xb08343b8b451) = box27970_6_gram29_run0 :=
  box27970_6_gram29_run0_eq

private def box27970_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram29_run0 0 0 3 11 (-124863385436578) false).map Grid.toRows)
private def box27970_6_gram29_left : Option (Grid 12) := box27970_6_gram29_leftRows.map Grid.ofRows
private theorem box27970_6_gram29_left_eq : splitChild? row27970Orientation.signs box27970_6_gram29_run0 0 0 3 11 (-124863385436578) false = box27970_6_gram29_left := by decide +kernel

private def box27970_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram29_run0 0 0 3 11 (-124863385436578) true).map Grid.toRows)
private def box27970_6_gram29_right : Option (Grid 12) := box27970_6_gram29_rightRows.map Grid.ofRows
private theorem box27970_6_gram29_right_eq : splitChild? row27970Orientation.signs box27970_6_gram29_run0 0 0 3 11 (-124863385436578) true = box27970_6_gram29_right := by decide +kernel

private def box27970_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram29_left.bind (run row27970Orientation.signs 12 0x61b3b083809163b99683918363b943b863b498b391b343b1))).map Grid.toRows)
private def box27970_6_gram30_run0 : Option (Grid 12) := box27970_6_gram30_run0Rows.map Grid.ofRows
private theorem box27970_6_gram30_run0_eq : (box27970_6_gram29_left.bind (run row27970Orientation.signs 12 0x61b3b083809163b99683918363b943b863b498b391b343b1)) = box27970_6_gram30_run0 := by decide +kernel

private theorem box27970_6_gram30_run : box27970_6_gram29_left.bind (run row27970Orientation.signs 12 0x61b3b083809163b99683918363b943b863b498b391b343b1) = box27970_6_gram30_run0 :=
  box27970_6_gram30_run0_eq

private def box27970_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram30_run0 0 0 1 11 (58492952334853) false).map Grid.toRows)
private def box27970_6_gram30_left : Option (Grid 12) := box27970_6_gram30_leftRows.map Grid.ofRows
private theorem box27970_6_gram30_left_eq : splitChild? row27970Orientation.signs box27970_6_gram30_run0 0 0 1 11 (58492952334853) false = box27970_6_gram30_left := by decide +kernel

private def box27970_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram30_run0 0 0 1 11 (58492952334853) true).map Grid.toRows)
private def box27970_6_gram30_right : Option (Grid 12) := box27970_6_gram30_rightRows.map Grid.ofRows
private theorem box27970_6_gram30_right_eq : splitChild? row27970Orientation.signs box27970_6_gram30_run0 0 0 1 11 (58492952334853) true = box27970_6_gram30_right := by decide +kernel

private def box27970_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram30_left.bind (run row27970Orientation.signs 22 0xb074b06464a36072706276b170b1b781a3b960b971b461b481b39083ba4364b143b180b140b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram31_run0 : Option (Grid 12) := box27970_6_gram31_run0Rows.map Grid.ofRows
private theorem box27970_6_gram31_run0_eq : (box27970_6_gram30_left.bind (run row27970Orientation.signs 22 0xb074b06464a36072706276b170b1b781a3b960b971b461b481b39083ba4364b143b180b140b1b781b451b031)) = box27970_6_gram31_run0 := by decide +kernel

private theorem box27970_6_gram31_run : box27970_6_gram30_left.bind (run row27970Orientation.signs 22 0xb074b06464a36072706276b170b1b781a3b960b971b461b481b39083ba4364b143b180b140b1b781b451b031) = box27970_6_gram31_run0 :=
  box27970_6_gram31_run0_eq

def box27970_6_gram31 : Tree 12 := .close 22 0xb074b06464a36072706276b170b1b781a3b960b971b461b481b39083ba4364b143b180b140b1b781b451b031
private theorem box27970_6_gram31_checked : box27970_6_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram31_run (by decide +kernel)

private def box27970_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram30_right.bind (run row27970Orientation.signs 32 0xa062a2b0ba9060b9b2a6ba74ba939083a253a05360b2a062a79152b03250a3b960b952b6b2a680b497a4a194ba7465b3a25360b284b1a7919781b261534194b032704310a3b963b973b870b497a4a194ba7481939683527350b140b1b7815341b03194b0a74073b843b8a09575b463b471b461b470b491b361b3b083908384b164b143b152b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram32_run0 : Option (Grid 12) := box27970_6_gram32_run0Rows.map Grid.ofRows
private theorem box27970_6_gram32_run0_eq : (box27970_6_gram30_right.bind (run row27970Orientation.signs 32 0xa062a2b0ba9060b9b2a6ba74ba939083a253a05360b2a062a79152b03250a3b960b952b6b2a680b497a4a194ba7465b3a25360b284b1a7919781b261534194b032704310a3b963b973b870b497a4a194ba7481939683527350b140b1b7815341b03194b0a74073b843b8a09575b463b471b461b470b491b361b3b083908384b164b143b152b180b150b140b1b781b451b031)) = box27970_6_gram32_run0 := by decide +kernel

private def box27970_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram32_run0.bind (run row27970Orientation.signs 32 0xa062a2b0ba9060b9b2a6ba74ba939083a253a05360b2a062a79152b03250a3b960b952b6b2a680b497a4a194ba7465b3a25360b284b1a7919781b261534194b032704310a3b963b973b870b497a4a194ba74))).map Grid.toRows)
private def box27970_6_gram32_run32 : Option (Grid 12) := box27970_6_gram32_run32Rows.map Grid.ofRows
private theorem box27970_6_gram32_run32_eq : (box27970_6_gram32_run0.bind (run row27970Orientation.signs 32 0xa062a2b0ba9060b9b2a6ba74ba939083a253a05360b2a062a79152b03250a3b960b952b6b2a680b497a4a194ba7465b3a25360b284b1a7919781b261534194b032704310a3b963b973b870b497a4a194ba74)) = box27970_6_gram32_run32 := by decide +kernel

private def box27970_6_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram32_run32.bind (run row27970Orientation.signs 9 0xa062a2b0ba9060b9b2a6ba74ba939083a253))).map Grid.toRows)
private def box27970_6_gram32_run64 : Option (Grid 12) := box27970_6_gram32_run64Rows.map Grid.ofRows
private theorem box27970_6_gram32_run64_eq : (box27970_6_gram32_run32.bind (run row27970Orientation.signs 9 0xa062a2b0ba9060b9b2a6ba74ba939083a253)) = box27970_6_gram32_run64 := by decide +kernel

private theorem box27970_6_gram32_run : box27970_6_gram30_right.bind (run row27970Orientation.signs 73 0xa062a2b0ba9060b9b2a6ba74ba939083a253a05360b2a062a79152b03250a3b960b952b6b2a680b497a4a194ba7465b3a25360b284b1a7919781b261534194b032704310a3b963b973b870b497a4a194ba7481939683527350b140b1b7815341b03194b0a74073b843b8a09575b463b471b461b470b491b361b3b083908384b164b143b152b180b150b140b1b781b451b031) = box27970_6_gram32_run64 :=
  run_from_eq row27970Orientation.signs 32 41 0xa062a2b0ba9060b9b2a6ba74ba939083a253a05360b2a062a79152b03250a3b960b952b6b2a680b497a4a194ba7465b3a25360b284b1a7919781b261534194b032704310a3b963b973b870b497a4a194ba7481939683527350b140b1b7815341b03194b0a74073b843b8a09575b463b471b461b470b491b361b3b083908384b164b143b152b180b150b140b1b781b451b031 box27970_6_gram32_run0_eq (run_from_eq row27970Orientation.signs 32 9 0xa062a2b0ba9060b9b2a6ba74ba939083a253a05360b2a062a79152b03250a3b960b952b6b2a680b497a4a194ba7465b3a25360b284b1a7919781b261534194b032704310a3b963b973b870b497a4a194ba74 box27970_6_gram32_run32_eq (box27970_6_gram32_run64_eq))

def box27970_6_gram32 : Tree 12 := .close 73 0xa062a2b0ba9060b9b2a6ba74ba939083a253a05360b2a062a79152b03250a3b960b952b6b2a680b497a4a194ba7465b3a25360b284b1a7919781b261534194b032704310a3b963b973b870b497a4a194ba7481939683527350b140b1b7815341b03194b0a74073b843b8a09575b463b471b461b470b491b361b3b083908384b164b143b152b180b150b140b1b781b451b031
private theorem box27970_6_gram32_checked : box27970_6_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram32_run (by decide +kernel)

def box27970_6_gram30 : Tree 12 := .split 12 0x61b3b083809163b99683918363b943b863b498b391b343b1 1 11 (58492952334853) box27970_6_gram31 box27970_6_gram32
private theorem box27970_6_gram30_checked : box27970_6_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram30_run box27970_6_gram30_left_eq box27970_6_gram30_right_eq box27970_6_gram31_checked box27970_6_gram32_checked

private def box27970_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram29_right.bind (run row27970Orientation.signs 26 0x706276b170b160b1b78161b08193607276b170b1b78171b461b464b391b361b3b781b03163b991b896b498b394b381b3b04343b1))).map Grid.toRows)
private def box27970_6_gram33_run0 : Option (Grid 12) := box27970_6_gram33_run0Rows.map Grid.ofRows
private theorem box27970_6_gram33_run0_eq : (box27970_6_gram29_right.bind (run row27970Orientation.signs 26 0x706276b170b160b1b78161b08193607276b170b1b78171b461b464b391b361b3b781b03163b991b896b498b394b381b3b04343b1)) = box27970_6_gram33_run0 := by decide +kernel

private theorem box27970_6_gram33_run : box27970_6_gram29_right.bind (run row27970Orientation.signs 26 0x706276b170b160b1b78161b08193607276b170b1b78171b461b464b391b361b3b781b03163b991b896b498b394b381b3b04343b1) = box27970_6_gram33_run0 :=
  box27970_6_gram33_run0_eq

def box27970_6_gram33 : Tree 12 := .close 26 0x706276b170b160b1b78161b08193607276b170b1b78171b461b464b391b361b3b781b03163b991b896b498b394b381b3b04343b1
private theorem box27970_6_gram33_checked : box27970_6_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram33_run (by decide +kernel)

def box27970_6_gram29 : Tree 12 := .split 3 0xb08343b8b451 3 11 (-124863385436578) box27970_6_gram30 box27970_6_gram33
private theorem box27970_6_gram29_checked : box27970_6_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram29_run box27970_6_gram29_left_eq box27970_6_gram29_right_eq box27970_6_gram30_checked box27970_6_gram33_checked

private def box27970_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram28_right.bind (run row27970Orientation.signs 19 0x827175b4b083b781a39580b4b0835341403143b863b471b480b4ba5484b143b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram34_run0 : Option (Grid 12) := box27970_6_gram34_run0Rows.map Grid.ofRows
private theorem box27970_6_gram34_run0_eq : (box27970_6_gram28_right.bind (run row27970Orientation.signs 19 0x827175b4b083b781a39580b4b0835341403143b863b471b480b4ba5484b143b1b781b451b031)) = box27970_6_gram34_run0 := by decide +kernel

private theorem box27970_6_gram34_run : box27970_6_gram28_right.bind (run row27970Orientation.signs 19 0x827175b4b083b781a39580b4b0835341403143b863b471b480b4ba5484b143b1b781b451b031) = box27970_6_gram34_run0 :=
  box27970_6_gram34_run0_eq

private def box27970_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram34_run0 0 0 3 11 (-124863385436578) false).map Grid.toRows)
private def box27970_6_gram34_left : Option (Grid 12) := box27970_6_gram34_leftRows.map Grid.ofRows
private theorem box27970_6_gram34_left_eq : splitChild? row27970Orientation.signs box27970_6_gram34_run0 0 0 3 11 (-124863385436578) false = box27970_6_gram34_left := by decide +kernel

private def box27970_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram34_run0 0 0 3 11 (-124863385436578) true).map Grid.toRows)
private def box27970_6_gram34_right : Option (Grid 12) := box27970_6_gram34_rightRows.map Grid.ofRows
private theorem box27970_6_gram34_right_eq : splitChild? row27970Orientation.signs box27970_6_gram34_run0 0 0 3 11 (-124863385436578) true = box27970_6_gram34_right := by decide +kernel

private def box27970_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram34_left.bind (run row27970Orientation.signs 32 0xb18381928271213092b792a632a6a2533250a3b952b6ba7465b350b1a791b781978163b997a4a194819396839183b0835273a753534194b063b973b843b863b480b498b391b3b083908343b180b1b031))).map Grid.toRows)
private def box27970_6_gram35_run0 : Option (Grid 12) := box27970_6_gram35_run0Rows.map Grid.ofRows
private theorem box27970_6_gram35_run0_eq : (box27970_6_gram34_left.bind (run row27970Orientation.signs 32 0xb18381928271213092b792a632a6a2533250a3b952b6ba7465b350b1a791b781978163b997a4a194819396839183b0835273a753534194b063b973b843b863b480b498b391b3b083908343b180b1b031)) = box27970_6_gram35_run0 := by decide +kernel

private def box27970_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram35_run0.bind (run row27970Orientation.signs 8 0xb18381928271213092b792a632a6a253))).map Grid.toRows)
private def box27970_6_gram35_run32 : Option (Grid 12) := box27970_6_gram35_run32Rows.map Grid.ofRows
private theorem box27970_6_gram35_run32_eq : (box27970_6_gram35_run0.bind (run row27970Orientation.signs 8 0xb18381928271213092b792a632a6a253)) = box27970_6_gram35_run32 := by decide +kernel

private theorem box27970_6_gram35_run : box27970_6_gram34_left.bind (run row27970Orientation.signs 40 0xb18381928271213092b792a632a6a2533250a3b952b6ba7465b350b1a791b781978163b997a4a194819396839183b0835273a753534194b063b973b843b863b480b498b391b3b083908343b180b1b031) = box27970_6_gram35_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0xb18381928271213092b792a632a6a2533250a3b952b6ba7465b350b1a791b781978163b997a4a194819396839183b0835273a753534194b063b973b843b863b480b498b391b3b083908343b180b1b031 box27970_6_gram35_run0_eq (box27970_6_gram35_run32_eq)

def box27970_6_gram35 : Tree 12 := .close 40 0xb18381928271213092b792a632a6a2533250a3b952b6ba7465b350b1a791b781978163b997a4a194819396839183b0835273a753534194b063b973b843b863b480b498b391b3b083908343b180b1b031
private theorem box27970_6_gram35_checked : box27970_6_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram35_run (by decide +kernel)

private def box27970_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram34_right.bind (run row27970Orientation.signs 12 0xa86363b9a895859396839183a8b963b998b391b3ba93b083))).map Grid.toRows)
private def box27970_6_gram36_run0 : Option (Grid 12) := box27970_6_gram36_run0Rows.map Grid.ofRows
private theorem box27970_6_gram36_run0_eq : (box27970_6_gram34_right.bind (run row27970Orientation.signs 12 0xa86363b9a895859396839183a8b963b998b391b3ba93b083)) = box27970_6_gram36_run0 := by decide +kernel

private theorem box27970_6_gram36_run : box27970_6_gram34_right.bind (run row27970Orientation.signs 12 0xa86363b9a895859396839183a8b963b998b391b3ba93b083) = box27970_6_gram36_run0 :=
  box27970_6_gram36_run0_eq

private def box27970_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram36_run0 0 0 1 11 (73864490034403) false).map Grid.toRows)
private def box27970_6_gram36_left : Option (Grid 12) := box27970_6_gram36_leftRows.map Grid.ofRows
private theorem box27970_6_gram36_left_eq : splitChild? row27970Orientation.signs box27970_6_gram36_run0 0 0 1 11 (73864490034403) false = box27970_6_gram36_left := by decide +kernel

private def box27970_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram36_run0 0 0 1 11 (73864490034403) true).map Grid.toRows)
private def box27970_6_gram36_right : Option (Grid 12) := box27970_6_gram36_rightRows.map Grid.ofRows
private theorem box27970_6_gram36_right_eq : splitChild? row27970Orientation.signs box27970_6_gram36_run0 0 0 1 11 (73864490034403) true = box27970_6_gram36_right := by decide +kernel

private def box27970_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram36_left.bind (run row27970Orientation.signs 32 0xa053a062a281827121b0a8b9a3b960b9b2a6a89596b4a184ba7495b3a253607285b184b170b1a791b7819781534194b052b091b03270a3b997b873b8a89571b470b4a184b27481b39083ba43a14385b184b143b180b170b150b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram37_run0 : Option (Grid 12) := box27970_6_gram37_run0Rows.map Grid.ofRows
private theorem box27970_6_gram37_run0_eq : (box27970_6_gram36_left.bind (run row27970Orientation.signs 32 0xa053a062a281827121b0a8b9a3b960b9b2a6a89596b4a184ba7495b3a253607285b184b170b1a791b7819781534194b052b091b03270a3b997b873b8a89571b470b4a184b27481b39083ba43a14385b184b143b180b170b150b1b781b451b031)) = box27970_6_gram37_run0 := by decide +kernel

private def box27970_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram37_run0.bind (run row27970Orientation.signs 16 0xa053a062a281827121b0a8b9a3b960b9b2a6a89596b4a184ba7495b3a2536072))).map Grid.toRows)
private def box27970_6_gram37_run32 : Option (Grid 12) := box27970_6_gram37_run32Rows.map Grid.ofRows
private theorem box27970_6_gram37_run32_eq : (box27970_6_gram37_run0.bind (run row27970Orientation.signs 16 0xa053a062a281827121b0a8b9a3b960b9b2a6a89596b4a184ba7495b3a2536072)) = box27970_6_gram37_run32 := by decide +kernel

private theorem box27970_6_gram37_run : box27970_6_gram36_left.bind (run row27970Orientation.signs 48 0xa053a062a281827121b0a8b9a3b960b9b2a6a89596b4a184ba7495b3a253607285b184b170b1a791b7819781534194b052b091b03270a3b997b873b8a89571b470b4a184b27481b39083ba43a14385b184b143b180b170b150b1b781b451b031) = box27970_6_gram37_run32 :=
  run_from_eq row27970Orientation.signs 32 16 0xa053a062a281827121b0a8b9a3b960b9b2a6a89596b4a184ba7495b3a253607285b184b170b1a791b7819781534194b052b091b03270a3b997b873b8a89571b470b4a184b27481b39083ba43a14385b184b143b180b170b150b1b781b451b031 box27970_6_gram37_run0_eq (box27970_6_gram37_run32_eq)

def box27970_6_gram37 : Tree 12 := .close 48 0xa053a062a281827121b0a8b9a3b960b9b2a6a89596b4a184ba7495b3a253607285b184b170b1a791b7819781534194b052b091b03270a3b997b873b8a89571b470b4a184b27481b39083ba43a14385b184b143b180b170b150b1b781b451b031
private theorem box27970_6_gram37_checked : box27970_6_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram37_run (by decide +kernel)

private def box27970_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram36_right.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b094a0ba90b2a6ba749083a253a05360b2a06252b1a79197812190923060b9b2a692a671b480b497a4a1849683b08390835273a753a25360b2b781b7415341403194b0a1b0a8b9a3b973b843b85287a895a09575b463b471b480b4b274ba5491b3b083908385b184b143b152b180b150b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram38_run0 : Option (Grid 12) := box27970_6_gram38_run0Rows.map Grid.ofRows
private theorem box27970_6_gram38_run0_eq : (box27970_6_gram36_right.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b094a0ba90b2a6ba749083a253a05360b2a06252b1a79197812190923060b9b2a692a671b480b497a4a1849683b08390835273a753a25360b2b781b7415341403194b0a1b0a8b9a3b973b843b85287a895a09575b463b471b480b4b274ba5491b3b083908385b184b143b152b180b150b1b781b451b031)) = box27970_6_gram38_run0 := by decide +kernel

private def box27970_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram38_run0.bind (run row27970Orientation.signs 31 0x90a4a06294b0a2b094a0ba90b2a6ba749083a253a05360b2a06252b1a79197812190923060b9b2a692a671b480b497a4a1849683b08390835273a753a253))).map Grid.toRows)
private def box27970_6_gram38_run32 : Option (Grid 12) := box27970_6_gram38_run32Rows.map Grid.ofRows
private theorem box27970_6_gram38_run32_eq : (box27970_6_gram38_run0.bind (run row27970Orientation.signs 31 0x90a4a06294b0a2b094a0ba90b2a6ba749083a253a05360b2a06252b1a79197812190923060b9b2a692a671b480b497a4a1849683b08390835273a753a253)) = box27970_6_gram38_run32 := by decide +kernel

private theorem box27970_6_gram38_run : box27970_6_gram36_right.bind (run row27970Orientation.signs 63 0x90a4a06294b0a2b094a0ba90b2a6ba749083a253a05360b2a06252b1a79197812190923060b9b2a692a671b480b497a4a1849683b08390835273a753a25360b2b781b7415341403194b0a1b0a8b9a3b973b843b85287a895a09575b463b471b480b4b274ba5491b3b083908385b184b143b152b180b150b1b781b451b031) = box27970_6_gram38_run32 :=
  run_from_eq row27970Orientation.signs 32 31 0x90a4a06294b0a2b094a0ba90b2a6ba749083a253a05360b2a06252b1a79197812190923060b9b2a692a671b480b497a4a1849683b08390835273a753a25360b2b781b7415341403194b0a1b0a8b9a3b973b843b85287a895a09575b463b471b480b4b274ba5491b3b083908385b184b143b152b180b150b1b781b451b031 box27970_6_gram38_run0_eq (box27970_6_gram38_run32_eq)

def box27970_6_gram38 : Tree 12 := .close 63 0x90a4a06294b0a2b094a0ba90b2a6ba749083a253a05360b2a06252b1a79197812190923060b9b2a692a671b480b497a4a1849683b08390835273a753a25360b2b781b7415341403194b0a1b0a8b9a3b973b843b85287a895a09575b463b471b480b4b274ba5491b3b083908385b184b143b152b180b150b1b781b451b031
private theorem box27970_6_gram38_checked : box27970_6_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram38_run (by decide +kernel)

def box27970_6_gram36 : Tree 12 := .split 12 0xa86363b9a895859396839183a8b963b998b391b3ba93b083 1 11 (73864490034403) box27970_6_gram37 box27970_6_gram38
private theorem box27970_6_gram36_checked : box27970_6_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram36_run box27970_6_gram36_left_eq box27970_6_gram36_right_eq box27970_6_gram37_checked box27970_6_gram38_checked

def box27970_6_gram34 : Tree 12 := .split 19 0x827175b4b083b781a39580b4b0835341403143b863b471b480b4ba5484b143b1b781b451b031 3 11 (-124863385436578) box27970_6_gram35 box27970_6_gram36
private theorem box27970_6_gram34_checked : box27970_6_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram34_run box27970_6_gram34_left_eq box27970_6_gram34_right_eq box27970_6_gram35_checked box27970_6_gram36_checked

def box27970_6_gram28 : Tree 12 := .split 1 0x98b3 1 11 (66178721184628) box27970_6_gram29 box27970_6_gram34
private theorem box27970_6_gram28_checked : box27970_6_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram28_run box27970_6_gram28_left_eq box27970_6_gram28_right_eq box27970_6_gram29_checked box27970_6_gram34_checked

def box27970_6_gram24 : Tree 12 := .split 3 0x75b4b781b451 3 11 (-136507749586644) box27970_6_gram25 box27970_6_gram28
theorem box27970_6_gram24_checked : box27970_6_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram24_run box27970_6_gram24_left_eq box27970_6_gram24_right_eq box27970_6_gram25_checked box27970_6_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
