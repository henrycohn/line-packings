module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram86_right.bind (run row19941Orientation.signs 9 0x65326320605250b1b073708181b3b051b731))).map Grid.toRows)
private def box19941_11_gram104_run0 : Option (Grid 12) := box19941_11_gram104_run0Rows.map Grid.ofRows
private theorem box19941_11_gram104_run0_eq : (box19941_11_gram86_right.bind (run row19941Orientation.signs 9 0x65326320605250b1b073708181b3b051b731)) = box19941_11_gram104_run0 := by decide +kernel

private theorem box19941_11_gram104_run : box19941_11_gram86_right.bind (run row19941Orientation.signs 9 0x65326320605250b1b073708181b3b051b731) = box19941_11_gram104_run0 :=
  box19941_11_gram104_run0_eq

private def box19941_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram104_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram104_left : Option (Grid 12) := box19941_11_gram104_leftRows.map Grid.ofRows
private theorem box19941_11_gram104_left_eq : splitChild? row19941Orientation.signs box19941_11_gram104_run0 0 0 4 11 (42833702452090) false = box19941_11_gram104_left := by decide +kernel

private def box19941_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram104_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram104_right : Option (Grid 12) := box19941_11_gram104_rightRows.map Grid.ofRows
private theorem box19941_11_gram104_right_eq : splitChild? row19941Orientation.signs box19941_11_gram104_run0 0 0 4 11 (42833702452090) true = box19941_11_gram104_right := by decide +kernel

private def box19941_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram104_left.bind (run row19941Orientation.signs 32 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a63265329781b0516375918470b350626532b05184b064b0637560b450626532b05164b0b6a7637560b4b6545062a632653264b0b6a7637560b4b654a632653264b0b6a76375a6326532b67163756532612063756532637560526532632075b450b4a8b387a374a3a653a253a2436052a3414231403174baa5b4a1b450b454b143b1))).map Grid.toRows)
private def box19941_11_gram105_run0 : Option (Grid 12) := box19941_11_gram105_run0Rows.map Grid.ofRows
private theorem box19941_11_gram105_run0_eq : (box19941_11_gram104_left.bind (run row19941Orientation.signs 32 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a63265329781b0516375918470b350626532b05184b064b0637560b450626532b05164b0b6a7637560b4b6545062a632653264b0b6a7637560b4b654a632653264b0b6a76375a6326532b67163756532612063756532637560526532632075b450b4a8b387a374a3a653a253a2436052a3414231403174baa5b4a1b450b454b143b1)) = box19941_11_gram105_run0 := by decide +kernel

private def box19941_11_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram105_run0.bind (run row19941Orientation.signs 32 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a63265329781b0516375918470b350626532b05184b064b0637560b450626532b05164b0b6a7637560b4b6545062a632653264b0b6a7637560b4b654a632653264b0))).map Grid.toRows)
private def box19941_11_gram105_run32 : Option (Grid 12) := box19941_11_gram105_run32Rows.map Grid.ofRows
private theorem box19941_11_gram105_run32_eq : (box19941_11_gram105_run0.bind (run row19941Orientation.signs 32 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a63265329781b0516375918470b350626532b05184b064b0637560b450626532b05164b0b6a7637560b4b6545062a632653264b0b6a7637560b4b654a632653264b0)) = box19941_11_gram105_run32 := by decide +kernel

private def box19941_11_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram105_run32.bind (run row19941Orientation.signs 20 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a632))).map Grid.toRows)
private def box19941_11_gram105_run64 : Option (Grid 12) := box19941_11_gram105_run64Rows.map Grid.ofRows
private theorem box19941_11_gram105_run64_eq : (box19941_11_gram105_run32.bind (run row19941Orientation.signs 20 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a632)) = box19941_11_gram105_run64 := by decide +kernel

private theorem box19941_11_gram105_run : box19941_11_gram104_left.bind (run row19941Orientation.signs 84 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a63265329781b0516375918470b350626532b05184b064b0637560b450626532b05164b0b6a7637560b4b6545062a632653264b0b6a7637560b4b654a632653264b0b6a76375a6326532b67163756532612063756532637560526532632075b450b4a8b387a374a3a653a253a2436052a3414231403174baa5b4a1b450b454b143b1) = box19941_11_gram105_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a63265329781b0516375918470b350626532b05184b064b0637560b450626532b05164b0b6a7637560b4b6545062a632653264b0b6a7637560b4b654a632653264b0b6a76375a6326532b67163756532612063756532637560526532632075b450b4a8b387a374a3a653a253a2436052a3414231403174baa5b4a1b450b454b143b1 box19941_11_gram105_run0_eq (run_from_eq row19941Orientation.signs 32 20 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a63265329781b0516375918470b350626532b05184b064b0637560b450626532b05164b0b6a7637560b4b6545062a632653264b0b6a7637560b4b654a632653264b0 box19941_11_gram105_run32_eq (box19941_11_gram105_run64_eq))

private def box19941_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram105_run64 0 0 3 11 (-125924476826763) false).map Grid.toRows)
private def box19941_11_gram105_left : Option (Grid 12) := box19941_11_gram105_leftRows.map Grid.ofRows
private theorem box19941_11_gram105_left_eq : splitChild? row19941Orientation.signs box19941_11_gram105_run64 0 0 3 11 (-125924476826763) false = box19941_11_gram105_left := by decide +kernel

private def box19941_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram105_run64 0 0 3 11 (-125924476826763) true).map Grid.toRows)
private def box19941_11_gram105_right : Option (Grid 12) := box19941_11_gram105_rightRows.map Grid.ofRows
private theorem box19941_11_gram105_right_eq : splitChild? row19941Orientation.signs box19941_11_gram105_run64 0 0 3 11 (-125924476826763) true = box19941_11_gram105_right := by decide +kernel

private def box19941_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram105_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram106_run0 : Option (Grid 12) := box19941_11_gram106_run0Rows.map Grid.ofRows
private theorem box19941_11_gram106_run0_eq : (box19941_11_gram105_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram106_run0 := by decide +kernel

private theorem box19941_11_gram106_run : box19941_11_gram105_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram106_run0 :=
  box19941_11_gram106_run0_eq

def box19941_11_gram106 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram106_checked : box19941_11_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram105_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram106_run (by decide +kernel)

private def box19941_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram105_right.bind (run row19941Orientation.signs 11 0x429664b542b59274b2a372a3a26365329271976163b0))).map Grid.toRows)
private def box19941_11_gram107_run0 : Option (Grid 12) := box19941_11_gram107_run0Rows.map Grid.ofRows
private theorem box19941_11_gram107_run0_eq : (box19941_11_gram105_right.bind (run row19941Orientation.signs 11 0x429664b542b59274b2a372a3a26365329271976163b0)) = box19941_11_gram107_run0 := by decide +kernel

private theorem box19941_11_gram107_run : box19941_11_gram105_right.bind (run row19941Orientation.signs 11 0x429664b542b59274b2a372a3a26365329271976163b0) = box19941_11_gram107_run0 :=
  box19941_11_gram107_run0_eq

def box19941_11_gram107 : Tree 12 := .close 11 0x429664b542b59274b2a372a3a26365329271976163b0
private theorem box19941_11_gram107_checked : box19941_11_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram105_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram107_run (by decide +kernel)

def box19941_11_gram105 : Tree 12 := .split 84 0xb6a74296928661b561b48694918482a372a3a263a653653284b064b063b0b6a76375b6548073a63265329781b0516375918470b350626532b05184b064b0637560b450626532b05164b0b6a7637560b4b6545062a632653264b0b6a7637560b4b654a632653264b0b6a76375a6326532b67163756532612063756532637560526532632075b450b4a8b387a374a3a653a253a2436052a3414231403174baa5b4a1b450b454b143b1 3 11 (-125924476826763) box19941_11_gram106 box19941_11_gram107
private theorem box19941_11_gram105_checked : box19941_11_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram104_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram105_run box19941_11_gram105_left_eq box19941_11_gram105_right_eq box19941_11_gram106_checked box19941_11_gram107_checked

private def box19941_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram104_right.bind (run row19941Orientation.signs 32 0x743043104098749664b5809470b3807390626532927197617261b05184b063b097a661b561b460b4a964b65470b35062653264b1b05161b5637561b460b4b654a6535062653263b0b6a7637560b49184b65471838173a6536532b671873164b0b6a76375a653725361526532637575b4a974605250b1a34184b074baa5b4a1b487b381b3b07354b143b1b341))).map Grid.toRows)
private def box19941_11_gram108_run0 : Option (Grid 12) := box19941_11_gram108_run0Rows.map Grid.ofRows
private theorem box19941_11_gram108_run0_eq : (box19941_11_gram104_right.bind (run row19941Orientation.signs 32 0x743043104098749664b5809470b3807390626532927197617261b05184b063b097a661b561b460b4a964b65470b35062653264b1b05161b5637561b460b4b654a6535062653263b0b6a7637560b49184b65471838173a6536532b671873164b0b6a76375a653725361526532637575b4a974605250b1a34184b074baa5b4a1b487b381b3b07354b143b1b341)) = box19941_11_gram108_run0 := by decide +kernel

private def box19941_11_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram108_run0.bind (run row19941Orientation.signs 32 0x743043104098749664b5809470b3807390626532927197617261b05184b063b097a661b561b460b4a964b65470b35062653264b1b05161b5637561b460b4b654a6535062653263b0b6a76375))).map Grid.toRows)
private def box19941_11_gram108_run32 : Option (Grid 12) := box19941_11_gram108_run32Rows.map Grid.ofRows
private theorem box19941_11_gram108_run32_eq : (box19941_11_gram108_run0.bind (run row19941Orientation.signs 32 0x743043104098749664b5809470b3807390626532927197617261b05184b063b097a661b561b460b4a964b65470b35062653264b1b05161b5637561b460b4b654a6535062653263b0b6a76375)) = box19941_11_gram108_run32 := by decide +kernel

private def box19941_11_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram108_run32.bind (run row19941Orientation.signs 6 0x743043104098749664b58094))).map Grid.toRows)
private def box19941_11_gram108_run64 : Option (Grid 12) := box19941_11_gram108_run64Rows.map Grid.ofRows
private theorem box19941_11_gram108_run64_eq : (box19941_11_gram108_run32.bind (run row19941Orientation.signs 6 0x743043104098749664b58094)) = box19941_11_gram108_run64 := by decide +kernel

private theorem box19941_11_gram108_run : box19941_11_gram104_right.bind (run row19941Orientation.signs 70 0x743043104098749664b5809470b3807390626532927197617261b05184b063b097a661b561b460b4a964b65470b35062653264b1b05161b5637561b460b4b654a6535062653263b0b6a7637560b49184b65471838173a6536532b671873164b0b6a76375a653725361526532637575b4a974605250b1a34184b074baa5b4a1b487b381b3b07354b143b1b341) = box19941_11_gram108_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x743043104098749664b5809470b3807390626532927197617261b05184b063b097a661b561b460b4a964b65470b35062653264b1b05161b5637561b460b4b654a6535062653263b0b6a7637560b49184b65471838173a6536532b671873164b0b6a76375a653725361526532637575b4a974605250b1a34184b074baa5b4a1b487b381b3b07354b143b1b341 box19941_11_gram108_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x743043104098749664b5809470b3807390626532927197617261b05184b063b097a661b561b460b4a964b65470b35062653264b1b05161b5637561b460b4b654a6535062653263b0b6a76375 box19941_11_gram108_run32_eq (box19941_11_gram108_run64_eq))

def box19941_11_gram108 : Tree 12 := .close 70 0x743043104098749664b5809470b3807390626532927197617261b05184b063b097a661b561b460b4a964b65470b35062653264b1b05161b5637561b460b4b654a6535062653263b0b6a7637560b49184b65471838173a6536532b671873164b0b6a76375a653725361526532637575b4a974605250b1a34184b074baa5b4a1b487b381b3b07354b143b1b341
private theorem box19941_11_gram108_checked : box19941_11_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram108_run (by decide +kernel)

def box19941_11_gram104 : Tree 12 := .split 9 0x65326320605250b1b073708181b3b051b731 4 11 (42833702452090) box19941_11_gram105 box19941_11_gram108
theorem box19941_11_gram104_checked : box19941_11_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram86_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram104_run box19941_11_gram104_left_eq box19941_11_gram104_right_eq box19941_11_gram105_checked box19941_11_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
