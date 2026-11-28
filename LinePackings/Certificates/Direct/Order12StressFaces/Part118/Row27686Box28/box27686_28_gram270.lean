module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram166_right.bind (run row27686Orientation.signs 9 0x81a370a3a38181a3a381a03181a3a351a931))).map Grid.toRows)
private def box27686_28_gram270_run0 : Option (Grid 12) := box27686_28_gram270_run0Rows.map Grid.ofRows
private theorem box27686_28_gram270_run0_eq : (box27686_28_gram166_right.bind (run row27686Orientation.signs 9 0x81a370a3a38181a3a381a03181a3a351a931)) = box27686_28_gram270_run0 := by decide +kernel

private theorem box27686_28_gram270_run : box27686_28_gram166_right.bind (run row27686Orientation.signs 9 0x81a370a3a38181a3a381a03181a3a351a931) = box27686_28_gram270_run0 :=
  box27686_28_gram270_run0_eq

private def box27686_28_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram270_run0 0 0 1 7 (-159772759918334) false).map Grid.toRows)
private def box27686_28_gram270_left : Option (Grid 12) := box27686_28_gram270_leftRows.map Grid.ofRows
private theorem box27686_28_gram270_left_eq : splitChild? row27686Orientation.signs box27686_28_gram270_run0 0 0 1 7 (-159772759918334) false = box27686_28_gram270_left := by decide +kernel

private def box27686_28_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram270_run0 0 0 1 7 (-159772759918334) true).map Grid.toRows)
private def box27686_28_gram270_right : Option (Grid 12) := box27686_28_gram270_rightRows.map Grid.ofRows
private theorem box27686_28_gram270_right_eq : splitChild? row27686Orientation.signs box27686_28_gram270_run0 0 0 1 7 (-159772759918334) true = box27686_28_gram270_right := by decide +kernel

private def box27686_28_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram270_left.bind (run row27686Orientation.signs 7 0x307171a5a17575a3a38175317130))).map Grid.toRows)
private def box27686_28_gram271_run0 : Option (Grid 12) := box27686_28_gram271_run0Rows.map Grid.ofRows
private theorem box27686_28_gram271_run0_eq : (box27686_28_gram270_left.bind (run row27686Orientation.signs 7 0x307171a5a17575a3a38175317130)) = box27686_28_gram271_run0 := by decide +kernel

private theorem box27686_28_gram271_run : box27686_28_gram270_left.bind (run row27686Orientation.signs 7 0x307171a5a17575a3a38175317130) = box27686_28_gram271_run0 :=
  box27686_28_gram271_run0_eq

def box27686_28_gram271 : Tree 12 := .close 7 0x307171a5a17575a3a38175317130
private theorem box27686_28_gram271_checked : box27686_28_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram270_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram271_run (by decide +kernel)

private theorem box27686_28_gram272_run : box27686_28_gram270_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram270_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram270_right

private def box27686_28_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram270_right 0 0 3 7 (-2567969841817) false).map Grid.toRows)
private def box27686_28_gram272_left : Option (Grid 12) := box27686_28_gram272_leftRows.map Grid.ofRows
private theorem box27686_28_gram272_left_eq : splitChild? row27686Orientation.signs box27686_28_gram270_right 0 0 3 7 (-2567969841817) false = box27686_28_gram272_left := by decide +kernel

private def box27686_28_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram270_right 0 0 3 7 (-2567969841817) true).map Grid.toRows)
private def box27686_28_gram272_right : Option (Grid 12) := box27686_28_gram272_rightRows.map Grid.ofRows
private theorem box27686_28_gram272_right_eq : splitChild? row27686Orientation.signs box27686_28_gram270_right 0 0 3 7 (-2567969841817) true = box27686_28_gram272_right := by decide +kernel

private def box27686_28_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram272_left.bind (run row27686Orientation.signs 2 0x71a3a073))).map Grid.toRows)
private def box27686_28_gram273_run0 : Option (Grid 12) := box27686_28_gram273_run0Rows.map Grid.ofRows
private theorem box27686_28_gram273_run0_eq : (box27686_28_gram272_left.bind (run row27686Orientation.signs 2 0x71a3a073)) = box27686_28_gram273_run0 := by decide +kernel

private theorem box27686_28_gram273_run : box27686_28_gram272_left.bind (run row27686Orientation.signs 2 0x71a3a073) = box27686_28_gram273_run0 :=
  box27686_28_gram273_run0_eq

private def box27686_28_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram273_run0 0 0 1 10 (184796931118729) false).map Grid.toRows)
private def box27686_28_gram273_left : Option (Grid 12) := box27686_28_gram273_leftRows.map Grid.ofRows
private theorem box27686_28_gram273_left_eq : splitChild? row27686Orientation.signs box27686_28_gram273_run0 0 0 1 10 (184796931118729) false = box27686_28_gram273_left := by decide +kernel

private def box27686_28_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram273_run0 0 0 1 10 (184796931118729) true).map Grid.toRows)
private def box27686_28_gram273_right : Option (Grid 12) := box27686_28_gram273_rightRows.map Grid.ofRows
private theorem box27686_28_gram273_right_eq : splitChild? row27686Orientation.signs box27686_28_gram273_run0 0 0 1 10 (184796931118729) true = box27686_28_gram273_right := by decide +kernel

private def box27686_28_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram273_left.bind (run row27686Orientation.signs 22 0x98408493984080a38493437598a397a38471a031a940847587a375a381a387a185a184a154a180a1a381a471))).map Grid.toRows)
private def box27686_28_gram274_run0 : Option (Grid 12) := box27686_28_gram274_run0Rows.map Grid.ofRows
private theorem box27686_28_gram274_run0_eq : (box27686_28_gram273_left.bind (run row27686Orientation.signs 22 0x98408493984080a38493437598a397a38471a031a940847587a375a381a387a185a184a154a180a1a381a471)) = box27686_28_gram274_run0 := by decide +kernel

private theorem box27686_28_gram274_run : box27686_28_gram273_left.bind (run row27686Orientation.signs 22 0x98408493984080a38493437598a397a38471a031a940847587a375a381a387a185a184a154a180a1a381a471) = box27686_28_gram274_run0 :=
  box27686_28_gram274_run0_eq

private def box27686_28_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram274_run0 0 0 1 7 (-140958063533183) false).map Grid.toRows)
private def box27686_28_gram274_left : Option (Grid 12) := box27686_28_gram274_leftRows.map Grid.ofRows
private theorem box27686_28_gram274_left_eq : splitChild? row27686Orientation.signs box27686_28_gram274_run0 0 0 1 7 (-140958063533183) false = box27686_28_gram274_left := by decide +kernel

private def box27686_28_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram274_run0 0 0 1 7 (-140958063533183) true).map Grid.toRows)
private def box27686_28_gram274_right : Option (Grid 12) := box27686_28_gram274_rightRows.map Grid.ofRows
private theorem box27686_28_gram274_right_eq : splitChild? row27686Orientation.signs box27686_28_gram274_run0 0 0 1 7 (-140958063533183) true = box27686_28_gram274_right := by decide +kernel

private def box27686_28_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram274_left.bind (run row27686Orientation.signs 17 0xb39875a381a39873a38187a381a38793a381974081a39073a3814031974043717031))).map Grid.toRows)
private def box27686_28_gram275_run0 : Option (Grid 12) := box27686_28_gram275_run0Rows.map Grid.ofRows
private theorem box27686_28_gram275_run0_eq : (box27686_28_gram274_left.bind (run row27686Orientation.signs 17 0xb39875a381a39873a38187a381a38793a381974081a39073a3814031974043717031)) = box27686_28_gram275_run0 := by decide +kernel

private theorem box27686_28_gram275_run : box27686_28_gram274_left.bind (run row27686Orientation.signs 17 0xb39875a381a39873a38187a381a38793a381974081a39073a3814031974043717031) = box27686_28_gram275_run0 :=
  box27686_28_gram275_run0_eq

private def box27686_28_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram275_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram275_left : Option (Grid 12) := box27686_28_gram275_leftRows.map Grid.ofRows
private theorem box27686_28_gram275_left_eq : splitChild? row27686Orientation.signs box27686_28_gram275_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram275_left := by decide +kernel

private def box27686_28_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram275_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram275_right : Option (Grid 12) := box27686_28_gram275_rightRows.map Grid.ofRows
private theorem box27686_28_gram275_right_eq : splitChild? row27686Orientation.signs box27686_28_gram275_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram275_right := by decide +kernel

private def box27686_28_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram275_left.bind (run row27686Orientation.signs 29 0xb973b753b3a9a9b8b7a8ba98b375b7a3b783a973ba819740b3a9a9b8b398b1988793a9739873ba814031974087a375a3b1939173537143717031))).map Grid.toRows)
private def box27686_28_gram276_run0 : Option (Grid 12) := box27686_28_gram276_run0Rows.map Grid.ofRows
private theorem box27686_28_gram276_run0_eq : (box27686_28_gram275_left.bind (run row27686Orientation.signs 29 0xb973b753b3a9a9b8b7a8ba98b375b7a3b783a973ba819740b3a9a9b8b398b1988793a9739873ba814031974087a375a3b1939173537143717031)) = box27686_28_gram276_run0 := by decide +kernel

private theorem box27686_28_gram276_run : box27686_28_gram275_left.bind (run row27686Orientation.signs 29 0xb973b753b3a9a9b8b7a8ba98b375b7a3b783a973ba819740b3a9a9b8b398b1988793a9739873ba814031974087a375a3b1939173537143717031) = box27686_28_gram276_run0 :=
  box27686_28_gram276_run0_eq

def box27686_28_gram276 : Tree 12 := .close 29 0xb973b753b3a9a9b8b7a8ba98b375b7a3b783a973ba819740b3a9a9b8b398b1988793a9739873ba814031974087a375a3b1939173537143717031
private theorem box27686_28_gram276_checked : box27686_28_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram275_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram276_run (by decide +kernel)

private def box27686_28_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram275_right.bind (run row27686Orientation.signs 32 0xb973b753b7a8ba98b397b375b7a397a387a375a3b783a973ba81a3519740b3a9a9b8b1988793b193ba83a97398735371a35140319740b398437587a375a3987391739073a3815471537175317031))).map Grid.toRows)
private def box27686_28_gram277_run0 : Option (Grid 12) := box27686_28_gram277_run0Rows.map Grid.ofRows
private theorem box27686_28_gram277_run0_eq : (box27686_28_gram275_right.bind (run row27686Orientation.signs 32 0xb973b753b7a8ba98b397b375b7a397a387a375a3b783a973ba81a3519740b3a9a9b8b1988793b193ba83a97398735371a35140319740b398437587a375a3987391739073a3815471537175317031)) = box27686_28_gram277_run0 := by decide +kernel

private def box27686_28_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram277_run0.bind (run row27686Orientation.signs 7 0xb973b753b7a8ba98b397b375b7a3))).map Grid.toRows)
private def box27686_28_gram277_run32 : Option (Grid 12) := box27686_28_gram277_run32Rows.map Grid.ofRows
private theorem box27686_28_gram277_run32_eq : (box27686_28_gram277_run0.bind (run row27686Orientation.signs 7 0xb973b753b7a8ba98b397b375b7a3)) = box27686_28_gram277_run32 := by decide +kernel

private theorem box27686_28_gram277_run : box27686_28_gram275_right.bind (run row27686Orientation.signs 39 0xb973b753b7a8ba98b397b375b7a397a387a375a3b783a973ba81a3519740b3a9a9b8b1988793b193ba83a97398735371a35140319740b398437587a375a3987391739073a3815471537175317031) = box27686_28_gram277_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb973b753b7a8ba98b397b375b7a397a387a375a3b783a973ba81a3519740b3a9a9b8b1988793b193ba83a97398735371a35140319740b398437587a375a3987391739073a3815471537175317031 box27686_28_gram277_run0_eq (box27686_28_gram277_run32_eq)

def box27686_28_gram277 : Tree 12 := .close 39 0xb973b753b7a8ba98b397b375b7a397a387a375a3b783a973ba81a3519740b3a9a9b8b1988793b193ba83a97398735371a35140319740b398437587a375a3987391739073a3815471537175317031
private theorem box27686_28_gram277_checked : box27686_28_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram275_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram277_run (by decide +kernel)

def box27686_28_gram275 : Tree 12 := .split 17 0xb39875a381a39873a38187a381a38793a381974081a39073a3814031974043717031 3 7 (-14329785043531) box27686_28_gram276 box27686_28_gram277
private theorem box27686_28_gram275_checked : box27686_28_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram274_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram275_run box27686_28_gram275_left_eq box27686_28_gram275_right_eq box27686_28_gram276_checked box27686_28_gram277_checked

private def box27686_28_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram274_right.bind (run row27686Orientation.signs 12 0x81a3a381a03181a3a38181a3a381403181a375a1a3814371))).map Grid.toRows)
private def box27686_28_gram278_run0 : Option (Grid 12) := box27686_28_gram278_run0Rows.map Grid.ofRows
private theorem box27686_28_gram278_run0_eq : (box27686_28_gram274_right.bind (run row27686Orientation.signs 12 0x81a3a381a03181a3a38181a3a381403181a375a1a3814371)) = box27686_28_gram278_run0 := by decide +kernel

private theorem box27686_28_gram278_run : box27686_28_gram274_right.bind (run row27686Orientation.signs 12 0x81a3a381a03181a3a38181a3a381403181a375a1a3814371) = box27686_28_gram278_run0 :=
  box27686_28_gram278_run0_eq

private def box27686_28_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram278_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram278_left : Option (Grid 12) := box27686_28_gram278_leftRows.map Grid.ofRows
private theorem box27686_28_gram278_left_eq : splitChild? row27686Orientation.signs box27686_28_gram278_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram278_left := by decide +kernel

private def box27686_28_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram278_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram278_right : Option (Grid 12) := box27686_28_gram278_rightRows.map Grid.ofRows
private theorem box27686_28_gram278_right_eq : splitChild? row27686Orientation.signs box27686_28_gram278_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram278_right := by decide +kernel

private def box27686_28_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram278_left.bind (run row27686Orientation.signs 32 0xb79597a375a3b7939573b75353719740b3a9a9b895b8b7a8b375ba83b783a9739873b573857387a185a175a1537140319740b7a8b3a8b39887a375a381a3b7839873a173907387a175a1ba81a3715371437170314031974087a371a370a3b193a1739143a38143717031))).map Grid.toRows)
private def box27686_28_gram279_run0 : Option (Grid 12) := box27686_28_gram279_run0Rows.map Grid.ofRows
private theorem box27686_28_gram279_run0_eq : (box27686_28_gram278_left.bind (run row27686Orientation.signs 32 0xb79597a375a3b7939573b75353719740b3a9a9b895b8b7a8b375ba83b783a9739873b573857387a185a175a1537140319740b7a8b3a8b39887a375a381a3b7839873a173907387a175a1ba81a3715371437170314031974087a371a370a3b193a1739143a38143717031)) = box27686_28_gram279_run0 := by decide +kernel

private def box27686_28_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram279_run0.bind (run row27686Orientation.signs 21 0xb79597a375a3b7939573b75353719740b3a9a9b895b8b7a8b375ba83b783a9739873b573857387a185a1))).map Grid.toRows)
private def box27686_28_gram279_run32 : Option (Grid 12) := box27686_28_gram279_run32Rows.map Grid.ofRows
private theorem box27686_28_gram279_run32_eq : (box27686_28_gram279_run0.bind (run row27686Orientation.signs 21 0xb79597a375a3b7939573b75353719740b3a9a9b895b8b7a8b375ba83b783a9739873b573857387a185a1)) = box27686_28_gram279_run32 := by decide +kernel

private theorem box27686_28_gram279_run : box27686_28_gram278_left.bind (run row27686Orientation.signs 53 0xb79597a375a3b7939573b75353719740b3a9a9b895b8b7a8b375ba83b783a9739873b573857387a185a175a1537140319740b7a8b3a8b39887a375a381a3b7839873a173907387a175a1ba81a3715371437170314031974087a371a370a3b193a1739143a38143717031) = box27686_28_gram279_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb79597a375a3b7939573b75353719740b3a9a9b895b8b7a8b375ba83b783a9739873b573857387a185a175a1537140319740b7a8b3a8b39887a375a381a3b7839873a173907387a175a1ba81a3715371437170314031974087a371a370a3b193a1739143a38143717031 box27686_28_gram279_run0_eq (box27686_28_gram279_run32_eq)

def box27686_28_gram279 : Tree 12 := .close 53 0xb79597a375a3b7939573b75353719740b3a9a9b895b8b7a8b375ba83b783a9739873b573857387a185a175a1537140319740b7a8b3a8b39887a375a381a3b7839873a173907387a175a1ba81a3715371437170314031974087a371a370a3b193a1739143a38143717031
private theorem box27686_28_gram279_checked : box27686_28_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram278_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram279_run (by decide +kernel)

private def box27686_28_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram278_right.bind (run row27686Orientation.signs 25 0xb7a887a381a3b193b78391739073507387a1ba81a381b39881a3b19398739740b3989873a17391739073974087a3a3817031))).map Grid.toRows)
private def box27686_28_gram280_run0 : Option (Grid 12) := box27686_28_gram280_run0Rows.map Grid.ofRows
private theorem box27686_28_gram280_run0_eq : (box27686_28_gram278_right.bind (run row27686Orientation.signs 25 0xb7a887a381a3b193b78391739073507387a1ba81a381b39881a3b19398739740b3989873a17391739073974087a3a3817031)) = box27686_28_gram280_run0 := by decide +kernel

private theorem box27686_28_gram280_run : box27686_28_gram278_right.bind (run row27686Orientation.signs 25 0xb7a887a381a3b193b78391739073507387a1ba81a381b39881a3b19398739740b3989873a17391739073974087a3a3817031) = box27686_28_gram280_run0 :=
  box27686_28_gram280_run0_eq

private def box27686_28_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram280_run0 0 0 1 10 (174213045520310) false).map Grid.toRows)
private def box27686_28_gram280_left : Option (Grid 12) := box27686_28_gram280_leftRows.map Grid.ofRows
private theorem box27686_28_gram280_left_eq : splitChild? row27686Orientation.signs box27686_28_gram280_run0 0 0 1 10 (174213045520310) false = box27686_28_gram280_left := by decide +kernel

private def box27686_28_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram280_run0 0 0 1 10 (174213045520310) true).map Grid.toRows)
private def box27686_28_gram280_right : Option (Grid 12) := box27686_28_gram280_rightRows.map Grid.ofRows
private theorem box27686_28_gram280_right_eq : splitChild? row27686Orientation.signs box27686_28_gram280_run0 0 0 1 10 (174213045520310) true = box27686_28_gram280_right := by decide +kernel

private def box27686_28_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram280_left.bind (run row27686Orientation.signs 32 0xb973b7539741b3a9a9b8b37591a3b79398739741a931b397b375917497a387a375a391a353a1a341a4909740a9b8b7a890a3987387a1ba81a031a9b8b198b1a587a391a381a39873b573917353a1ba81a381a9409740a9b8b7a8b398b1a587a381a3b78390839873b57387a175a153a180a1ba81a381a471a051a0319740))).map Grid.toRows)
private def box27686_28_gram281_run0 : Option (Grid 12) := box27686_28_gram281_run0Rows.map Grid.ofRows
private theorem box27686_28_gram281_run0_eq : (box27686_28_gram280_left.bind (run row27686Orientation.signs 32 0xb973b7539741b3a9a9b8b37591a3b79398739741a931b397b375917497a387a375a391a353a1a341a4909740a9b8b7a890a3987387a1ba81a031a9b8b198b1a587a391a381a39873b573917353a1ba81a381a9409740a9b8b7a8b398b1a587a381a3b78390839873b57387a175a153a180a1ba81a381a471a051a0319740)) = box27686_28_gram281_run0 := by decide +kernel

private def box27686_28_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram281_run0.bind (run row27686Orientation.signs 31 0xb973b7539741b3a9a9b8b37591a3b79398739741a931b397b375917497a387a375a391a353a1a341a4909740a9b8b7a890a3987387a1ba81a031a9b8b198))).map Grid.toRows)
private def box27686_28_gram281_run32 : Option (Grid 12) := box27686_28_gram281_run32Rows.map Grid.ofRows
private theorem box27686_28_gram281_run32_eq : (box27686_28_gram281_run0.bind (run row27686Orientation.signs 31 0xb973b7539741b3a9a9b8b37591a3b79398739741a931b397b375917497a387a375a391a353a1a341a4909740a9b8b7a890a3987387a1ba81a031a9b8b198)) = box27686_28_gram281_run32 := by decide +kernel

private theorem box27686_28_gram281_run : box27686_28_gram280_left.bind (run row27686Orientation.signs 63 0xb973b7539741b3a9a9b8b37591a3b79398739741a931b397b375917497a387a375a391a353a1a341a4909740a9b8b7a890a3987387a1ba81a031a9b8b198b1a587a391a381a39873b573917353a1ba81a381a9409740a9b8b7a8b398b1a587a381a3b78390839873b57387a175a153a180a1ba81a381a471a051a0319740) = box27686_28_gram281_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb973b7539741b3a9a9b8b37591a3b79398739741a931b397b375917497a387a375a391a353a1a341a4909740a9b8b7a890a3987387a1ba81a031a9b8b198b1a587a391a381a39873b573917353a1ba81a381a9409740a9b8b7a8b398b1a587a381a3b78390839873b57387a175a153a180a1ba81a381a471a051a0319740 box27686_28_gram281_run0_eq (box27686_28_gram281_run32_eq)

def box27686_28_gram281 : Tree 12 := .close 63 0xb973b7539741b3a9a9b8b37591a3b79398739741a931b397b375917497a387a375a391a353a1a341a4909740a9b8b7a890a3987387a1ba81a031a9b8b198b1a587a391a381a39873b573917353a1ba81a381a9409740a9b8b7a8b398b1a587a381a3b78390839873b57387a175a153a180a1ba81a381a471a051a0319740
private theorem box27686_28_gram281_checked : box27686_28_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram280_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram281_run (by decide +kernel)

private def box27686_28_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram280_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_28_gram282_run0 : Option (Grid 12) := box27686_28_gram282_run0Rows.map Grid.ofRows
private theorem box27686_28_gram282_run0_eq : (box27686_28_gram280_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_28_gram282_run0 := by decide +kernel

private theorem box27686_28_gram282_run : box27686_28_gram280_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_28_gram282_run0 :=
  box27686_28_gram282_run0_eq

def box27686_28_gram282 : Tree 12 := .close 1 0xa031
private theorem box27686_28_gram282_checked : box27686_28_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram280_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram282_run (by decide +kernel)

def box27686_28_gram280 : Tree 12 := .split 25 0xb7a887a381a3b193b78391739073507387a1ba81a381b39881a3b19398739740b3989873a17391739073974087a3a3817031 1 10 (174213045520310) box27686_28_gram281 box27686_28_gram282
private theorem box27686_28_gram280_checked : box27686_28_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram278_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram280_run box27686_28_gram280_left_eq box27686_28_gram280_right_eq box27686_28_gram281_checked box27686_28_gram282_checked

def box27686_28_gram278 : Tree 12 := .split 12 0x81a3a381a03181a3a38181a3a381403181a375a1a3814371 3 7 (-14329785043531) box27686_28_gram279 box27686_28_gram280
private theorem box27686_28_gram278_checked : box27686_28_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram274_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram278_run box27686_28_gram278_left_eq box27686_28_gram278_right_eq box27686_28_gram279_checked box27686_28_gram280_checked

def box27686_28_gram274 : Tree 12 := .split 22 0x98408493984080a38493437598a397a38471a031a940847587a375a381a387a185a184a154a180a1a381a471 1 7 (-140958063533183) box27686_28_gram275 box27686_28_gram278
private theorem box27686_28_gram274_checked : box27686_28_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram273_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram274_run box27686_28_gram274_left_eq box27686_28_gram274_right_eq box27686_28_gram275_checked box27686_28_gram278_checked

private def box27686_28_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram273_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_28_gram283_run0 : Option (Grid 12) := box27686_28_gram283_run0Rows.map Grid.ofRows
private theorem box27686_28_gram283_run0_eq : (box27686_28_gram273_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_28_gram283_run0 := by decide +kernel

private theorem box27686_28_gram283_run : box27686_28_gram273_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_28_gram283_run0 :=
  box27686_28_gram283_run0_eq

def box27686_28_gram283 : Tree 12 := .close 1 0xa031
private theorem box27686_28_gram283_checked : box27686_28_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram283_run (by decide +kernel)

def box27686_28_gram273 : Tree 12 := .split 2 0x71a3a073 1 10 (184796931118729) box27686_28_gram274 box27686_28_gram283
private theorem box27686_28_gram273_checked : box27686_28_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram273_run box27686_28_gram273_left_eq box27686_28_gram273_right_eq box27686_28_gram274_checked box27686_28_gram283_checked

private def box27686_28_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram272_right.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27686_28_gram284_run0 : Option (Grid 12) := box27686_28_gram284_run0Rows.map Grid.ofRows
private theorem box27686_28_gram284_run0_eq : (box27686_28_gram272_right.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_28_gram284_run0 := by decide +kernel

private theorem box27686_28_gram284_run : box27686_28_gram272_right.bind (run row27686Orientation.signs 2 0x95415471) = box27686_28_gram284_run0 :=
  box27686_28_gram284_run0_eq

private def box27686_28_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram284_run0 0 0 1 10 (186598911097747) false).map Grid.toRows)
private def box27686_28_gram284_left : Option (Grid 12) := box27686_28_gram284_leftRows.map Grid.ofRows
private theorem box27686_28_gram284_left_eq : splitChild? row27686Orientation.signs box27686_28_gram284_run0 0 0 1 10 (186598911097747) false = box27686_28_gram284_left := by decide +kernel

private def box27686_28_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram284_run0 0 0 1 10 (186598911097747) true).map Grid.toRows)
private def box27686_28_gram284_right : Option (Grid 12) := box27686_28_gram284_rightRows.map Grid.ofRows
private theorem box27686_28_gram284_right_eq : splitChild? row27686Orientation.signs box27686_28_gram284_run0 0 0 1 10 (186598911097747) true = box27686_28_gram284_right := by decide +kernel

private def box27686_28_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram284_left.bind (run row27686Orientation.signs 15 0x8475437598a397a387a35471a94075a381a387a185a184a1a381a471a031))).map Grid.toRows)
private def box27686_28_gram285_run0 : Option (Grid 12) := box27686_28_gram285_run0Rows.map Grid.ofRows
private theorem box27686_28_gram285_run0_eq : (box27686_28_gram284_left.bind (run row27686Orientation.signs 15 0x8475437598a397a387a35471a94075a381a387a185a184a1a381a471a031)) = box27686_28_gram285_run0 := by decide +kernel

private theorem box27686_28_gram285_run : box27686_28_gram284_left.bind (run row27686Orientation.signs 15 0x8475437598a397a387a35471a94075a381a387a185a184a1a381a471a031) = box27686_28_gram285_run0 :=
  box27686_28_gram285_run0_eq

private def box27686_28_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram285_run0 0 0 1 7 (-139367146471105) false).map Grid.toRows)
private def box27686_28_gram285_left : Option (Grid 12) := box27686_28_gram285_leftRows.map Grid.ofRows
private theorem box27686_28_gram285_left_eq : splitChild? row27686Orientation.signs box27686_28_gram285_run0 0 0 1 7 (-139367146471105) false = box27686_28_gram285_left := by decide +kernel

private def box27686_28_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram285_run0 0 0 1 7 (-139367146471105) true).map Grid.toRows)
private def box27686_28_gram285_right : Option (Grid 12) := box27686_28_gram285_rightRows.map Grid.ofRows
private theorem box27686_28_gram285_right_eq : splitChild? row27686Orientation.signs box27686_28_gram285_run0 0 0 1 7 (-139367146471105) true = box27686_28_gram285_right := by decide +kernel

private def box27686_28_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram285_left.bind (run row27686Orientation.signs 6 0xa031a37575a3a38153717531))).map Grid.toRows)
private def box27686_28_gram286_run0 : Option (Grid 12) := box27686_28_gram286_run0Rows.map Grid.ofRows
private theorem box27686_28_gram286_run0_eq : (box27686_28_gram285_left.bind (run row27686Orientation.signs 6 0xa031a37575a3a38153717531)) = box27686_28_gram286_run0 := by decide +kernel

private theorem box27686_28_gram286_run : box27686_28_gram285_left.bind (run row27686Orientation.signs 6 0xa031a37575a3a38153717531) = box27686_28_gram286_run0 :=
  box27686_28_gram286_run0_eq

def box27686_28_gram286 : Tree 12 := .close 6 0xa031a37575a3a38153717531
private theorem box27686_28_gram286_checked : box27686_28_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram285_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram286_run (by decide +kernel)

private def box27686_28_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram285_right.bind (run row27686Orientation.signs 7 0x984080a38493507384714371a031))).map Grid.toRows)
private def box27686_28_gram287_run0 : Option (Grid 12) := box27686_28_gram287_run0Rows.map Grid.ofRows
private theorem box27686_28_gram287_run0_eq : (box27686_28_gram285_right.bind (run row27686Orientation.signs 7 0x984080a38493507384714371a031)) = box27686_28_gram287_run0 := by decide +kernel

private theorem box27686_28_gram287_run : box27686_28_gram285_right.bind (run row27686Orientation.signs 7 0x984080a38493507384714371a031) = box27686_28_gram287_run0 :=
  box27686_28_gram287_run0_eq

private def box27686_28_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram287_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram287_left : Option (Grid 12) := box27686_28_gram287_leftRows.map Grid.ofRows
private theorem box27686_28_gram287_left_eq : splitChild? row27686Orientation.signs box27686_28_gram287_run0 0 0 3 7 (9193845359897) false = box27686_28_gram287_left := by decide +kernel

private def box27686_28_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram287_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram287_right : Option (Grid 12) := box27686_28_gram287_rightRows.map Grid.ofRows
private theorem box27686_28_gram287_right_eq : splitChild? row27686Orientation.signs box27686_28_gram287_run0 0 0 3 7 (9193845359897) true = box27686_28_gram287_right := by decide +kernel

private def box27686_28_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram287_left.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_28_gram288_run0 : Option (Grid 12) := box27686_28_gram288_run0Rows.map Grid.ofRows
private theorem box27686_28_gram288_run0_eq : (box27686_28_gram287_left.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_28_gram288_run0 := by decide +kernel

private theorem box27686_28_gram288_run : box27686_28_gram287_left.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_28_gram288_run0 :=
  box27686_28_gram288_run0_eq

private def box27686_28_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram288_run0 0 0 1 10 (175093864949295) false).map Grid.toRows)
private def box27686_28_gram288_left : Option (Grid 12) := box27686_28_gram288_leftRows.map Grid.ofRows
private theorem box27686_28_gram288_left_eq : splitChild? row27686Orientation.signs box27686_28_gram288_run0 0 0 1 10 (175093864949295) false = box27686_28_gram288_left := by decide +kernel

private def box27686_28_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram288_run0 0 0 1 10 (175093864949295) true).map Grid.toRows)
private def box27686_28_gram288_right : Option (Grid 12) := box27686_28_gram288_rightRows.map Grid.ofRows
private theorem box27686_28_gram288_right_eq : splitChild? row27686Orientation.signs box27686_28_gram288_run0 0 0 1 10 (175093864949295) true = box27686_28_gram288_right := by decide +kernel

private def box27686_28_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram288_left.bind (run row27686Orientation.signs 14 0x87a381a390a3a381a94081a390a3a381a94081a3a983a341a471a051))).map Grid.toRows)
private def box27686_28_gram289_run0 : Option (Grid 12) := box27686_28_gram289_run0Rows.map Grid.ofRows
private theorem box27686_28_gram289_run0_eq : (box27686_28_gram288_left.bind (run row27686Orientation.signs 14 0x87a381a390a3a381a94081a390a3a381a94081a3a983a341a471a051)) = box27686_28_gram289_run0 := by decide +kernel

private theorem box27686_28_gram289_run : box27686_28_gram288_left.bind (run row27686Orientation.signs 14 0x87a381a390a3a381a94081a390a3a381a94081a3a983a341a471a051) = box27686_28_gram289_run0 :=
  box27686_28_gram289_run0_eq

private def box27686_28_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram289_run0 0 0 1 7 (-129164339747490) false).map Grid.toRows)
private def box27686_28_gram289_left : Option (Grid 12) := box27686_28_gram289_leftRows.map Grid.ofRows
private theorem box27686_28_gram289_left_eq : splitChild? row27686Orientation.signs box27686_28_gram289_run0 0 0 1 7 (-129164339747490) false = box27686_28_gram289_left := by decide +kernel

private def box27686_28_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram289_run0 0 0 1 7 (-129164339747490) true).map Grid.toRows)
private def box27686_28_gram289_right : Option (Grid 12) := box27686_28_gram289_rightRows.map Grid.ofRows
private theorem box27686_28_gram289_right_eq : splitChild? row27686Orientation.signs box27686_28_gram289_run0 0 0 1 7 (-129164339747490) true = box27686_28_gram289_right := by decide +kernel

private def box27686_28_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram289_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b781537132a0b3a9a9b8b7a8b19891a575a381a38793ba83b183a97398739573a273a351a03132a0974095b8b3a8b39887a375a39873b5738573a273907385a153718741a341a031403132709740b39887a38493b7839873907387a175a1a381a47143713271753170319740))).map Grid.toRows)
private def box27686_28_gram290_run0 : Option (Grid 12) := box27686_28_gram290_run0Rows.map Grid.ofRows
private theorem box27686_28_gram290_run0_eq : (box27686_28_gram289_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b781537132a0b3a9a9b8b7a8b19891a575a381a38793ba83b183a97398739573a273a351a03132a0974095b8b3a8b39887a375a39873b5738573a273907385a153718741a341a031403132709740b39887a38493b7839873907387a175a1a381a47143713271753170319740)) = box27686_28_gram290_run0 := by decide +kernel

private def box27686_28_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram290_run0.bind (run row27686Orientation.signs 27 0xb265b573b2735273b753b781537132a0b3a9a9b8b7a8b19891a575a381a38793ba83b183a97398739573a273a351a03132a0974095b8))).map Grid.toRows)
private def box27686_28_gram290_run32 : Option (Grid 12) := box27686_28_gram290_run32Rows.map Grid.ofRows
private theorem box27686_28_gram290_run32_eq : (box27686_28_gram290_run0.bind (run row27686Orientation.signs 27 0xb265b573b2735273b753b781537132a0b3a9a9b8b7a8b19891a575a381a38793ba83b183a97398739573a273a351a03132a0974095b8)) = box27686_28_gram290_run32 := by decide +kernel

private theorem box27686_28_gram290_run : box27686_28_gram289_left.bind (run row27686Orientation.signs 59 0xb265b573b2735273b753b781537132a0b3a9a9b8b7a8b19891a575a381a38793ba83b183a97398739573a273a351a03132a0974095b8b3a8b39887a375a39873b5738573a273907385a153718741a341a031403132709740b39887a38493b7839873907387a175a1a381a47143713271753170319740) = box27686_28_gram290_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb265b573b2735273b753b781537132a0b3a9a9b8b7a8b19891a575a381a38793ba83b183a97398739573a273a351a03132a0974095b8b3a8b39887a375a39873b5738573a273907385a153718741a341a031403132709740b39887a38493b7839873907387a175a1a381a47143713271753170319740 box27686_28_gram290_run0_eq (box27686_28_gram290_run32_eq)

def box27686_28_gram290 : Tree 12 := .close 59 0xb265b573b2735273b753b781537132a0b3a9a9b8b7a8b19891a575a381a38793ba83b183a97398739573a273a351a03132a0974095b8b3a8b39887a375a39873b5738573a273907385a153718741a341a031403132709740b39887a38493b7839873907387a175a1a381a47143713271753170319740
private theorem box27686_28_gram290_checked : box27686_28_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram289_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram290_run (by decide +kernel)

private def box27686_28_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram289_right.bind (run row27686Orientation.signs 32 0x43b9b475b375b7a3ba93b793b5735471b3a9a9b8b7a8b398b37575a3b793b783a9739873b57387a1ba819740b7a8b3a8b39897a387a381a390a3b193a983b78398739173ba815371a341a0314031a9409740b3a8b398b19398739073914387a175a1a471a371437170319740))).map Grid.toRows)
private def box27686_28_gram291_run0 : Option (Grid 12) := box27686_28_gram291_run0Rows.map Grid.ofRows
private theorem box27686_28_gram291_run0_eq : (box27686_28_gram289_right.bind (run row27686Orientation.signs 32 0x43b9b475b375b7a3ba93b793b5735471b3a9a9b8b7a8b398b37575a3b793b783a9739873b57387a1ba819740b7a8b3a8b39897a387a381a390a3b193a983b78398739173ba815371a341a0314031a9409740b3a8b398b19398739073914387a175a1a471a371437170319740)) = box27686_28_gram291_run0 := by decide +kernel

private def box27686_28_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram291_run0.bind (run row27686Orientation.signs 22 0x43b9b475b375b7a3ba93b793b5735471b3a9a9b8b7a8b398b37575a3b793b783a9739873b57387a1ba819740))).map Grid.toRows)
private def box27686_28_gram291_run32 : Option (Grid 12) := box27686_28_gram291_run32Rows.map Grid.ofRows
private theorem box27686_28_gram291_run32_eq : (box27686_28_gram291_run0.bind (run row27686Orientation.signs 22 0x43b9b475b375b7a3ba93b793b5735471b3a9a9b8b7a8b398b37575a3b793b783a9739873b57387a1ba819740)) = box27686_28_gram291_run32 := by decide +kernel

private theorem box27686_28_gram291_run : box27686_28_gram289_right.bind (run row27686Orientation.signs 54 0x43b9b475b375b7a3ba93b793b5735471b3a9a9b8b7a8b398b37575a3b793b783a9739873b57387a1ba819740b7a8b3a8b39897a387a381a390a3b193a983b78398739173ba815371a341a0314031a9409740b3a8b398b19398739073914387a175a1a471a371437170319740) = box27686_28_gram291_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x43b9b475b375b7a3ba93b793b5735471b3a9a9b8b7a8b398b37575a3b793b783a9739873b57387a1ba819740b7a8b3a8b39897a387a381a390a3b193a983b78398739173ba815371a341a0314031a9409740b3a8b398b19398739073914387a175a1a471a371437170319740 box27686_28_gram291_run0_eq (box27686_28_gram291_run32_eq)

def box27686_28_gram291 : Tree 12 := .close 54 0x43b9b475b375b7a3ba93b793b5735471b3a9a9b8b7a8b398b37575a3b793b783a9739873b57387a1ba819740b7a8b3a8b39897a387a381a390a3b193a983b78398739173ba815371a341a0314031a9409740b3a8b398b19398739073914387a175a1a471a371437170319740
private theorem box27686_28_gram291_checked : box27686_28_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram289_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram291_run (by decide +kernel)

def box27686_28_gram289 : Tree 12 := .split 14 0x87a381a390a3a381a94081a390a3a381a94081a3a983a341a471a051 1 7 (-129164339747490) box27686_28_gram290 box27686_28_gram291
private theorem box27686_28_gram289_checked : box27686_28_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram288_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram289_run box27686_28_gram289_left_eq box27686_28_gram289_right_eq box27686_28_gram290_checked box27686_28_gram291_checked

private def box27686_28_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram288_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_28_gram292_run0 : Option (Grid 12) := box27686_28_gram292_run0Rows.map Grid.ofRows
private theorem box27686_28_gram292_run0_eq : (box27686_28_gram288_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_28_gram292_run0 := by decide +kernel

private theorem box27686_28_gram292_run : box27686_28_gram288_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_28_gram292_run0 :=
  box27686_28_gram292_run0_eq

def box27686_28_gram292 : Tree 12 := .close 1 0xa031
private theorem box27686_28_gram292_checked : box27686_28_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram288_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram292_run (by decide +kernel)

def box27686_28_gram288 : Tree 12 := .split 3 0x403143717031 1 10 (175093864949295) box27686_28_gram289 box27686_28_gram292
private theorem box27686_28_gram288_checked : box27686_28_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram287_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram288_run box27686_28_gram288_left_eq box27686_28_gram288_right_eq box27686_28_gram289_checked box27686_28_gram292_checked

private def box27686_28_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram287_right.bind (run row27686Orientation.signs 32 0xa9b89073ba8153717051437587a375a381a3b1939873a351503140319740b3a8b39891a5a9739873957390735471537170519740437587a375a3a351705150314031907354715371437575a35471a3515371974075a39173a3515371403175a35371437175317031))).map Grid.toRows)
private def box27686_28_gram293_run0 : Option (Grid 12) := box27686_28_gram293_run0Rows.map Grid.ofRows
private theorem box27686_28_gram293_run0_eq : (box27686_28_gram287_right.bind (run row27686Orientation.signs 32 0xa9b89073ba8153717051437587a375a381a3b1939873a351503140319740b3a8b39891a5a9739873957390735471537170519740437587a375a3a351705150314031907354715371437575a35471a3515371974075a39173a3515371403175a35371437175317031)) = box27686_28_gram293_run0 := by decide +kernel

private def box27686_28_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram293_run0.bind (run row27686Orientation.signs 20 0xa9b89073ba8153717051437587a375a381a3b1939873a351503140319740b3a8b39891a5a9739873))).map Grid.toRows)
private def box27686_28_gram293_run32 : Option (Grid 12) := box27686_28_gram293_run32Rows.map Grid.ofRows
private theorem box27686_28_gram293_run32_eq : (box27686_28_gram293_run0.bind (run row27686Orientation.signs 20 0xa9b89073ba8153717051437587a375a381a3b1939873a351503140319740b3a8b39891a5a9739873)) = box27686_28_gram293_run32 := by decide +kernel

private theorem box27686_28_gram293_run : box27686_28_gram287_right.bind (run row27686Orientation.signs 52 0xa9b89073ba8153717051437587a375a381a3b1939873a351503140319740b3a8b39891a5a9739873957390735471537170519740437587a375a3a351705150314031907354715371437575a35471a3515371974075a39173a3515371403175a35371437175317031) = box27686_28_gram293_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa9b89073ba8153717051437587a375a381a3b1939873a351503140319740b3a8b39891a5a9739873957390735471537170519740437587a375a3a351705150314031907354715371437575a35471a3515371974075a39173a3515371403175a35371437175317031 box27686_28_gram293_run0_eq (box27686_28_gram293_run32_eq)

private def box27686_28_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram293_run32 0 0 1 10 (175326014752101) false).map Grid.toRows)
private def box27686_28_gram293_left : Option (Grid 12) := box27686_28_gram293_leftRows.map Grid.ofRows
private theorem box27686_28_gram293_left_eq : splitChild? row27686Orientation.signs box27686_28_gram293_run32 0 0 1 10 (175326014752101) false = box27686_28_gram293_left := by decide +kernel

private def box27686_28_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram293_run32 0 0 1 10 (175326014752101) true).map Grid.toRows)
private def box27686_28_gram293_right : Option (Grid 12) := box27686_28_gram293_rightRows.map Grid.ofRows
private theorem box27686_28_gram293_right_eq : splitChild? row27686Orientation.signs box27686_28_gram293_run32 0 0 1 10 (175326014752101) true = box27686_28_gram293_right := by decide +kernel

private def box27686_28_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram293_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a39873a27387a15371a341a031403132a0a490a9409740a9b8b7a8437587a375a381a390a370a39873a27387a1ba81a351403132a0a9409740a9b8b19891a5437590a3b19398739573a273ba8154715371a031403132a03270a9409740b3a8b39891a5437587a375a381a390a370a3a97398739573a471a351a051a03140319740))).map Grid.toRows)
private def box27686_28_gram294_run0 : Option (Grid 12) := box27686_28_gram294_run0Rows.map Grid.ofRows
private theorem box27686_28_gram294_run0_eq : (box27686_28_gram293_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a39873a27387a15371a341a031403132a0a490a9409740a9b8b7a8437587a375a381a390a370a39873a27387a1ba81a351403132a0a9409740a9b8b19891a5437590a3b19398739573a273ba8154715371a031403132a03270a9409740b3a8b39891a5437587a375a381a390a370a3a97398739573a471a351a051a03140319740)) = box27686_28_gram294_run0 := by decide +kernel

private def box27686_28_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram294_run0.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a39873a27387a15371a341a031403132a0a490a9409740a9b8b7a8437587a375a381a390a370a39873a27387a1ba81a351403132a0a9409740a9b8b19891a54375))).map Grid.toRows)
private def box27686_28_gram294_run32 : Option (Grid 12) := box27686_28_gram294_run32Rows.map Grid.ofRows
private theorem box27686_28_gram294_run32_eq : (box27686_28_gram294_run0.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a39873a27387a15371a341a031403132a0a490a9409740a9b8b7a8437587a375a381a390a370a39873a27387a1ba81a351403132a0a9409740a9b8b19891a54375)) = box27686_28_gram294_run32 := by decide +kernel

private def box27686_28_gram294_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram294_run32.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a3))).map Grid.toRows)
private def box27686_28_gram294_run64 : Option (Grid 12) := box27686_28_gram294_run64Rows.map Grid.ofRows
private theorem box27686_28_gram294_run64_eq : (box27686_28_gram294_run32.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a3)) = box27686_28_gram294_run64 := by decide +kernel

private def box27686_28_gram294_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram294_run64.bind (run row27686Orientation.signs 15 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8))).map Grid.toRows)
private def box27686_28_gram294_run96 : Option (Grid 12) := box27686_28_gram294_run96Rows.map Grid.ofRows
private theorem box27686_28_gram294_run96_eq : (box27686_28_gram294_run64.bind (run row27686Orientation.signs 15 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8)) = box27686_28_gram294_run96 := by decide +kernel

private theorem box27686_28_gram294_run : box27686_28_gram293_left.bind (run row27686Orientation.signs 111 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a39873a27387a15371a341a031403132a0a490a9409740a9b8b7a8437587a375a381a390a370a39873a27387a1ba81a351403132a0a9409740a9b8b19891a5437590a3b19398739573a273ba8154715371a031403132a03270a9409740b3a8b39891a5437587a375a381a390a370a3a97398739573a471a351a051a03140319740) = box27686_28_gram294_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a39873a27387a15371a341a031403132a0a490a9409740a9b8b7a8437587a375a381a390a370a39873a27387a1ba81a351403132a0a9409740a9b8b19891a5437590a3b19398739573a273ba8154715371a031403132a03270a9409740b3a8b39891a5437587a375a381a390a370a3a97398739573a471a351a051a03140319740 box27686_28_gram294_run0_eq (run_from_eq row27686Orientation.signs 32 47 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a39873a27387a15371a341a031403132a0a490a9409740a9b8b7a8437587a375a381a390a370a39873a27387a1ba81a351403132a0a9409740a9b8b19891a54375 box27686_28_gram294_run32_eq (run_from_eq row27686Orientation.signs 32 15 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a3 box27686_28_gram294_run64_eq (box27686_28_gram294_run96_eq)))

def box27686_28_gram294 : Tree 12 := .close 111 0xa152a25152b6b265b573b273a27352732173b7325371a34132a0a490a9b8b7a8b39752b6b375b26587a375a390a39873b573a273527387a1b7815371a341a03132a0a490a9409740a9b8b7a8b198b397917497a387a375a381a390a370a39873a27387a15371a341a031403132a0a490a9409740a9b8b7a8437587a375a381a390a370a39873a27387a1ba81a351403132a0a9409740a9b8b19891a5437590a3b19398739573a273ba8154715371a031403132a03270a9409740b3a8b39891a5437587a375a381a390a370a3a97398739573a471a351a051a03140319740
private theorem box27686_28_gram294_checked : box27686_28_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram293_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram294_run (by decide +kernel)

private def box27686_28_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram293_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_28_gram295_run0 : Option (Grid 12) := box27686_28_gram295_run0Rows.map Grid.ofRows
private theorem box27686_28_gram295_run0_eq : (box27686_28_gram293_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_28_gram295_run0 := by decide +kernel

private theorem box27686_28_gram295_run : box27686_28_gram293_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_28_gram295_run0 :=
  box27686_28_gram295_run0_eq

def box27686_28_gram295 : Tree 12 := .close 1 0xa031
private theorem box27686_28_gram295_checked : box27686_28_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram293_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram295_run (by decide +kernel)

def box27686_28_gram293 : Tree 12 := .split 52 0xa9b89073ba8153717051437587a375a381a3b1939873a351503140319740b3a8b39891a5a9739873957390735471537170519740437587a375a3a351705150314031907354715371437575a35471a3515371974075a39173a3515371403175a35371437175317031 1 10 (175326014752101) box27686_28_gram294 box27686_28_gram295
private theorem box27686_28_gram293_checked : box27686_28_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram287_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram293_run box27686_28_gram293_left_eq box27686_28_gram293_right_eq box27686_28_gram294_checked box27686_28_gram295_checked

def box27686_28_gram287 : Tree 12 := .split 7 0x984080a38493507384714371a031 3 7 (9193845359897) box27686_28_gram288 box27686_28_gram293
private theorem box27686_28_gram287_checked : box27686_28_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram285_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram287_run box27686_28_gram287_left_eq box27686_28_gram287_right_eq box27686_28_gram288_checked box27686_28_gram293_checked

def box27686_28_gram285 : Tree 12 := .split 15 0x8475437598a397a387a35471a94075a381a387a185a184a1a381a471a031 1 7 (-139367146471105) box27686_28_gram286 box27686_28_gram287
private theorem box27686_28_gram285_checked : box27686_28_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram285_run box27686_28_gram285_left_eq box27686_28_gram285_right_eq box27686_28_gram286_checked box27686_28_gram287_checked

private def box27686_28_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram284_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_28_gram296_run0 : Option (Grid 12) := box27686_28_gram296_run0Rows.map Grid.ofRows
private theorem box27686_28_gram296_run0_eq : (box27686_28_gram284_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_28_gram296_run0 := by decide +kernel

private theorem box27686_28_gram296_run : box27686_28_gram284_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_28_gram296_run0 :=
  box27686_28_gram296_run0_eq

def box27686_28_gram296 : Tree 12 := .close 1 0xa031
private theorem box27686_28_gram296_checked : box27686_28_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram284_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram296_run (by decide +kernel)

def box27686_28_gram284 : Tree 12 := .split 2 0x95415471 1 10 (186598911097747) box27686_28_gram285 box27686_28_gram296
private theorem box27686_28_gram284_checked : box27686_28_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram272_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram284_run box27686_28_gram284_left_eq box27686_28_gram284_right_eq box27686_28_gram285_checked box27686_28_gram296_checked

def box27686_28_gram272 : Tree 12 := .split 0 0x0 3 7 (-2567969841817) box27686_28_gram273 box27686_28_gram284
private theorem box27686_28_gram272_checked : box27686_28_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram270_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram272_run box27686_28_gram272_left_eq box27686_28_gram272_right_eq box27686_28_gram273_checked box27686_28_gram284_checked

def box27686_28_gram270 : Tree 12 := .split 9 0x81a370a3a38181a3a381a03181a3a351a931 1 7 (-159772759918334) box27686_28_gram271 box27686_28_gram272
theorem box27686_28_gram270_checked : box27686_28_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram166_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram270_run box27686_28_gram270_left_eq box27686_28_gram270_right_eq box27686_28_gram271_checked box27686_28_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
