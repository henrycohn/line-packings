module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box11.Bounds

/-! # Gram checks for row 29713 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1))).map Grid.toRows)
private def box29713_11_gram32_run0 : Option (Grid 12) := box29713_11_gram32_run0Rows.map Grid.ofRows
private theorem box29713_11_gram32_run0_eq : (box29713_11_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1)) = box29713_11_gram32_run0 := by decide +kernel

private theorem box29713_11_gram32_run : box29713_11_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1) = box29713_11_gram32_run0 :=
  box29713_11_gram32_run0_eq

private def box29713_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram32_run0 0 0 5 10 (-72417643399147) false).map Grid.toRows)
private def box29713_11_gram32_left : Option (Grid 12) := box29713_11_gram32_leftRows.map Grid.ofRows
private theorem box29713_11_gram32_left_eq : splitChild? row29713Orientation.signs box29713_11_gram32_run0 0 0 5 10 (-72417643399147) false = box29713_11_gram32_left := by decide +kernel

private def box29713_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram32_run0 0 0 5 10 (-72417643399147) true).map Grid.toRows)
private def box29713_11_gram32_right : Option (Grid 12) := box29713_11_gram32_rightRows.map Grid.ofRows
private theorem box29713_11_gram32_right_eq : splitChild? row29713Orientation.signs box29713_11_gram32_run0 0 0 5 10 (-72417643399147) true = box29713_11_gram32_right := by decide +kernel

private def box29713_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram32_left.bind (run row29713Orientation.signs 5 0xb89171a5a27591a3a153))).map Grid.toRows)
private def box29713_11_gram33_run0 : Option (Grid 12) := box29713_11_gram33_run0Rows.map Grid.ofRows
private theorem box29713_11_gram33_run0_eq : (box29713_11_gram32_left.bind (run row29713Orientation.signs 5 0xb89171a5a27591a3a153)) = box29713_11_gram33_run0 := by decide +kernel

private theorem box29713_11_gram33_run : box29713_11_gram32_left.bind (run row29713Orientation.signs 5 0xb89171a5a27591a3a153) = box29713_11_gram33_run0 :=
  box29713_11_gram33_run0_eq

private def box29713_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram33_run0 0 0 1 10 (142593270780491) false).map Grid.toRows)
private def box29713_11_gram33_left : Option (Grid 12) := box29713_11_gram33_leftRows.map Grid.ofRows
private theorem box29713_11_gram33_left_eq : splitChild? row29713Orientation.signs box29713_11_gram33_run0 0 0 1 10 (142593270780491) false = box29713_11_gram33_left := by decide +kernel

private def box29713_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram33_run0 0 0 1 10 (142593270780491) true).map Grid.toRows)
private def box29713_11_gram33_right : Option (Grid 12) := box29713_11_gram33_rightRows.map Grid.ofRows
private theorem box29713_11_gram33_right_eq : splitChild? row29713Orientation.signs box29713_11_gram33_run0 0 0 1 10 (142593270780491) true = box29713_11_gram33_right := by decide +kernel

private def box29713_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram33_left.bind (run row29713Orientation.signs 4 0x96b1b6a5a541a031))).map Grid.toRows)
private def box29713_11_gram34_run0 : Option (Grid 12) := box29713_11_gram34_run0Rows.map Grid.ofRows
private theorem box29713_11_gram34_run0_eq : (box29713_11_gram33_left.bind (run row29713Orientation.signs 4 0x96b1b6a5a541a031)) = box29713_11_gram34_run0 := by decide +kernel

private theorem box29713_11_gram34_run : box29713_11_gram33_left.bind (run row29713Orientation.signs 4 0x96b1b6a5a541a031) = box29713_11_gram34_run0 :=
  box29713_11_gram34_run0_eq

private def box29713_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram34_run0 0 0 5 10 (-86480632807257) false).map Grid.toRows)
private def box29713_11_gram34_left : Option (Grid 12) := box29713_11_gram34_leftRows.map Grid.ofRows
private theorem box29713_11_gram34_left_eq : splitChild? row29713Orientation.signs box29713_11_gram34_run0 0 0 5 10 (-86480632807257) false = box29713_11_gram34_left := by decide +kernel

private def box29713_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram34_run0 0 0 5 10 (-86480632807257) true).map Grid.toRows)
private def box29713_11_gram34_right : Option (Grid 12) := box29713_11_gram34_rightRows.map Grid.ofRows
private theorem box29713_11_gram34_right_eq : splitChild? row29713Orientation.signs box29713_11_gram34_run0 0 0 5 10 (-86480632807257) true = box29713_11_gram34_right := by decide +kernel

private def box29713_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram34_left.bind (run row29713Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box29713_11_gram35_run0 : Option (Grid 12) := box29713_11_gram35_run0Rows.map Grid.ofRows
private theorem box29713_11_gram35_run0_eq : (box29713_11_gram34_left.bind (run row29713Orientation.signs 1 0x41a5)) = box29713_11_gram35_run0 := by decide +kernel

private theorem box29713_11_gram35_run : box29713_11_gram34_left.bind (run row29713Orientation.signs 1 0x41a5) = box29713_11_gram35_run0 :=
  box29713_11_gram35_run0_eq

def box29713_11_gram35 : Tree 12 := .close 1 0x41a5
private theorem box29713_11_gram35_checked : box29713_11_gram35.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram35_run (by decide +kernel)

private def box29713_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram34_right.bind (run row29713Orientation.signs 10 0xb4618396b36596b19681b86176b5b6a573a561a5))).map Grid.toRows)
private def box29713_11_gram36_run0 : Option (Grid 12) := box29713_11_gram36_run0Rows.map Grid.ofRows
private theorem box29713_11_gram36_run0_eq : (box29713_11_gram34_right.bind (run row29713Orientation.signs 10 0xb4618396b36596b19681b86176b5b6a573a561a5)) = box29713_11_gram36_run0 := by decide +kernel

private theorem box29713_11_gram36_run : box29713_11_gram34_right.bind (run row29713Orientation.signs 10 0xb4618396b36596b19681b86176b5b6a573a561a5) = box29713_11_gram36_run0 :=
  box29713_11_gram36_run0_eq

private def box29713_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram36_run0 0 0 1 10 (129140716565942) false).map Grid.toRows)
private def box29713_11_gram36_left : Option (Grid 12) := box29713_11_gram36_leftRows.map Grid.ofRows
private theorem box29713_11_gram36_left_eq : splitChild? row29713Orientation.signs box29713_11_gram36_run0 0 0 1 10 (129140716565942) false = box29713_11_gram36_left := by decide +kernel

private def box29713_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram36_run0 0 0 1 10 (129140716565942) true).map Grid.toRows)
private def box29713_11_gram36_right : Option (Grid 12) := box29713_11_gram36_rightRows.map Grid.ofRows
private theorem box29713_11_gram36_right_eq : splitChild? row29713Orientation.signs box29713_11_gram36_run0 0 0 1 10 (129140716565942) true = box29713_11_gram36_right := by decide +kernel

private def box29713_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram36_left.bind (run row29713Orientation.signs 16 0x836464b5b4a5a87443a1a47087b173a14051504171a0b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_11_gram37_run0 : Option (Grid 12) := box29713_11_gram37_run0Rows.map Grid.ofRows
private theorem box29713_11_gram37_run0_eq : (box29713_11_gram36_left.bind (run row29713Orientation.signs 16 0x836464b5b4a5a87443a1a47087b173a14051504171a0b0a150a140a1a451a031)) = box29713_11_gram37_run0 := by decide +kernel

private theorem box29713_11_gram37_run : box29713_11_gram36_left.bind (run row29713Orientation.signs 16 0x836464b5b4a5a87443a1a47087b173a14051504171a0b0a150a140a1a451a031) = box29713_11_gram37_run0 :=
  box29713_11_gram37_run0_eq

private def box29713_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram37_run0 0 0 5 10 (-79449138103202) false).map Grid.toRows)
private def box29713_11_gram37_left : Option (Grid 12) := box29713_11_gram37_leftRows.map Grid.ofRows
private theorem box29713_11_gram37_left_eq : splitChild? row29713Orientation.signs box29713_11_gram37_run0 0 0 5 10 (-79449138103202) false = box29713_11_gram37_left := by decide +kernel

private def box29713_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram37_run0 0 0 5 10 (-79449138103202) true).map Grid.toRows)
private def box29713_11_gram37_right : Option (Grid 12) := box29713_11_gram37_rightRows.map Grid.ofRows
private theorem box29713_11_gram37_right_eq : splitChild? row29713Orientation.signs box29713_11_gram37_run0 0 0 5 10 (-79449138103202) true = box29713_11_gram37_right := by decide +kernel

private def box29713_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram37_left.bind (run row29713Orientation.signs 21 0xa48664b5b465a465a8646483a8438643867287a1a83163ba83b964b5b6a576a5b4a5b3a543a1a45175a0))).map Grid.toRows)
private def box29713_11_gram38_run0 : Option (Grid 12) := box29713_11_gram38_run0Rows.map Grid.ofRows
private theorem box29713_11_gram38_run0_eq : (box29713_11_gram37_left.bind (run row29713Orientation.signs 21 0xa48664b5b465a465a8646483a8438643867287a1a83163ba83b964b5b6a576a5b4a5b3a543a1a45175a0)) = box29713_11_gram38_run0 := by decide +kernel

private theorem box29713_11_gram38_run : box29713_11_gram37_left.bind (run row29713Orientation.signs 21 0xa48664b5b465a465a8646483a8438643867287a1a83163ba83b964b5b6a576a5b4a5b3a543a1a45175a0) = box29713_11_gram38_run0 :=
  box29713_11_gram38_run0_eq

def box29713_11_gram38 : Tree 12 := .close 21 0xa48664b5b465a465a8646483a8438643867287a1a83163ba83b964b5b6a576a5b4a5b3a543a1a45175a0
private theorem box29713_11_gram38_checked : box29713_11_gram38.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram38_run (by decide +kernel)

private def box29713_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram37_right.bind (run row29713Orientation.signs 31 0x806280518631803163ba60ba83b9b398b8a6b0a5a86581748364b0a385638743864385436043867287a185a1a83163ba83b964b5b6a576a5b4a5b3a561a5))).map Grid.toRows)
private def box29713_11_gram39_run0 : Option (Grid 12) := box29713_11_gram39_run0Rows.map Grid.ofRows
private theorem box29713_11_gram39_run0_eq : (box29713_11_gram37_right.bind (run row29713Orientation.signs 31 0x806280518631803163ba60ba83b9b398b8a6b0a5a86581748364b0a385638743864385436043867287a185a1a83163ba83b964b5b6a576a5b4a5b3a561a5)) = box29713_11_gram39_run0 := by decide +kernel

private theorem box29713_11_gram39_run : box29713_11_gram37_right.bind (run row29713Orientation.signs 31 0x806280518631803163ba60ba83b9b398b8a6b0a5a86581748364b0a385638743864385436043867287a185a1a83163ba83b964b5b6a576a5b4a5b3a561a5) = box29713_11_gram39_run0 :=
  box29713_11_gram39_run0_eq

def box29713_11_gram39 : Tree 12 := .close 31 0x806280518631803163ba60ba83b9b398b8a6b0a5a86581748364b0a385638743864385436043867287a185a1a83163ba83b964b5b6a576a5b4a5b3a561a5
private theorem box29713_11_gram39_checked : box29713_11_gram39.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram39_run (by decide +kernel)

def box29713_11_gram37 : Tree 12 := .split 16 0x836464b5b4a5a87443a1a47087b173a14051504171a0b0a150a140a1a451a031 5 10 (-79449138103202) box29713_11_gram38 box29713_11_gram39
private theorem box29713_11_gram37_checked : box29713_11_gram37.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram37_run box29713_11_gram37_left_eq box29713_11_gram37_right_eq box29713_11_gram38_checked box29713_11_gram39_checked

private def box29713_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram36_right.bind (run row29713Orientation.signs 20 0x9281926121a761a5a27575a471a48174a15491a371a387538543a9b185a173a143a152a1a45171a0))).map Grid.toRows)
private def box29713_11_gram40_run0 : Option (Grid 12) := box29713_11_gram40_run0Rows.map Grid.ofRows
private theorem box29713_11_gram40_run0_eq : (box29713_11_gram36_right.bind (run row29713Orientation.signs 20 0x9281926121a761a5a27575a471a48174a15491a371a387538543a9b185a173a143a152a1a45171a0)) = box29713_11_gram40_run0 := by decide +kernel

private theorem box29713_11_gram40_run : box29713_11_gram36_right.bind (run row29713Orientation.signs 20 0x9281926121a761a5a27575a471a48174a15491a371a387538543a9b185a173a143a152a1a45171a0) = box29713_11_gram40_run0 :=
  box29713_11_gram40_run0_eq

def box29713_11_gram40 : Tree 12 := .close 20 0x9281926121a761a5a27575a471a48174a15491a371a387538543a9b185a173a143a152a1a45171a0
private theorem box29713_11_gram40_checked : box29713_11_gram40.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram40_run (by decide +kernel)

def box29713_11_gram36 : Tree 12 := .split 10 0xb4618396b36596b19681b86176b5b6a573a561a5 1 10 (129140716565942) box29713_11_gram37 box29713_11_gram40
private theorem box29713_11_gram36_checked : box29713_11_gram36.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box29713_11_gram36_run box29713_11_gram36_left_eq box29713_11_gram36_right_eq box29713_11_gram37_checked box29713_11_gram40_checked

def box29713_11_gram34 : Tree 12 := .split 4 0x96b1b6a5a541a031 5 10 (-86480632807257) box29713_11_gram35 box29713_11_gram36
private theorem box29713_11_gram34_checked : box29713_11_gram34.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram34_run box29713_11_gram34_left_eq box29713_11_gram34_right_eq box29713_11_gram35_checked box29713_11_gram36_checked

private def box29713_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram33_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_11_gram41_run0 : Option (Grid 12) := box29713_11_gram41_run0Rows.map Grid.ofRows
private theorem box29713_11_gram41_run0_eq : (box29713_11_gram33_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_11_gram41_run0 := by decide +kernel

private theorem box29713_11_gram41_run : box29713_11_gram33_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_11_gram41_run0 :=
  box29713_11_gram41_run0_eq

def box29713_11_gram41 : Tree 12 := .close 1 0xa051
private theorem box29713_11_gram41_checked : box29713_11_gram41.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram41_run (by decide +kernel)

def box29713_11_gram33 : Tree 12 := .split 5 0xb89171a5a27591a3a153 1 10 (142593270780491) box29713_11_gram34 box29713_11_gram41
private theorem box29713_11_gram33_checked : box29713_11_gram33.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram33_run box29713_11_gram33_left_eq box29713_11_gram33_right_eq box29713_11_gram34_checked box29713_11_gram41_checked

private def box29713_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram32_right.bind (run row29713Orientation.signs 32 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891b8614361534163ba83b9a5b6438664b5b6a5b4a5b3a561a58364816461838672b861b46163ba83b9a5b664b5b6a576a5b4a5b3a561a58164875385438672b861436183b9a5b664b5b6a576a561a587638563b861b46163ba83b9a5b664b5b6a576a5b4a5b3a573a561a5b861b461a5b6b6a561a5b365a5b676b5b6a5a5b6b6a5))).map Grid.toRows)
private def box29713_11_gram42_run0 : Option (Grid 12) := box29713_11_gram42_run0Rows.map Grid.ofRows
private theorem box29713_11_gram42_run0_eq : (box29713_11_gram32_right.bind (run row29713Orientation.signs 32 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891b8614361534163ba83b9a5b6438664b5b6a5b4a5b3a561a58364816461838672b861b46163ba83b9a5b664b5b6a576a5b4a5b3a561a58164875385438672b861436183b9a5b664b5b6a576a561a587638563b861b46163ba83b9a5b664b5b6a576a5b4a5b3a573a561a5b861b461a5b6b6a561a5b365a5b676b5b6a5a5b6b6a5)) = box29713_11_gram42_run0 := by decide +kernel

private def box29713_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram42_run0.bind (run row29713Orientation.signs 32 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891b8614361534163ba83b9a5b6438664b5b6a5b4a5b3a561a58364816461838672b861b46163ba83b9a5b664b5b6a576a5b4a5b3a561a58164875385438672b861))).map Grid.toRows)
private def box29713_11_gram42_run32 : Option (Grid 12) := box29713_11_gram42_run32Rows.map Grid.ofRows
private theorem box29713_11_gram42_run32_eq : (box29713_11_gram42_run0.bind (run row29713Orientation.signs 32 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891b8614361534163ba83b9a5b6438664b5b6a5b4a5b3a561a58364816461838672b861b46163ba83b9a5b664b5b6a576a5b4a5b3a561a58164875385438672b861)) = box29713_11_gram42_run32 := by decide +kernel

private def box29713_11_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram42_run32.bind (run row29713Orientation.signs 16 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891))).map Grid.toRows)
private def box29713_11_gram42_run64 : Option (Grid 12) := box29713_11_gram42_run64Rows.map Grid.ofRows
private theorem box29713_11_gram42_run64_eq : (box29713_11_gram42_run32.bind (run row29713Orientation.signs 16 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891)) = box29713_11_gram42_run64 := by decide +kernel

private theorem box29713_11_gram42_run : box29713_11_gram32_right.bind (run row29713Orientation.signs 80 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891b8614361534163ba83b9a5b6438664b5b6a5b4a5b3a561a58364816461838672b861b46163ba83b9a5b664b5b6a576a5b4a5b3a561a58164875385438672b861436183b9a5b664b5b6a576a561a587638563b861b46163ba83b9a5b664b5b6a576a5b4a5b3a573a561a5b861b461a5b6b6a561a5b365a5b676b5b6a5a5b6b6a5) = box29713_11_gram42_run64 :=
  run_from_eq row29713Orientation.signs 32 48 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891b8614361534163ba83b9a5b6438664b5b6a5b4a5b3a561a58364816461838672b861b46163ba83b9a5b664b5b6a576a5b4a5b3a561a58164875385438672b861436183b9a5b664b5b6a576a561a587638563b861b46163ba83b9a5b664b5b6a576a5b4a5b3a573a561a5b861b461a5b6b6a561a5b365a5b676b5b6a5a5b6b6a5 box29713_11_gram42_run0_eq (run_from_eq row29713Orientation.signs 32 16 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891b8614361534163ba83b9a5b6438664b5b6a5b4a5b3a561a58364816461838672b861b46163ba83b9a5b664b5b6a576a5b4a5b3a561a58164875385438672b861 box29713_11_gram42_run32_eq (box29713_11_gram42_run64_eq))

def box29713_11_gram42 : Tree 12 := .close 80 0x806286318031603163ba83b9b398b3a561a5836481546183856385436043b891b8614361534163ba83b9a5b6438664b5b6a5b4a5b3a561a58364816461838672b861b46163ba83b9a5b664b5b6a576a5b4a5b3a561a58164875385438672b861436183b9a5b664b5b6a576a561a587638563b861b46163ba83b9a5b664b5b6a576a5b4a5b3a573a561a5b861b461a5b6b6a561a5b365a5b676b5b6a5a5b6b6a5
private theorem box29713_11_gram42_checked : box29713_11_gram42.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram42_run (by decide +kernel)

def box29713_11_gram32 : Tree 12 := .split 1 0xa9b1 5 10 (-72417643399147) box29713_11_gram33 box29713_11_gram42
theorem box29713_11_gram32_checked : box29713_11_gram32.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_11_gram32_run box29713_11_gram32_left_eq box29713_11_gram32_right_eq box29713_11_gram33_checked box29713_11_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
