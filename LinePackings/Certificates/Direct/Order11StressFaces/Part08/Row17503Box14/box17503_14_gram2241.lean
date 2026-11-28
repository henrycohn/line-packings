module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2240_left.bind (run row17503Orientation.signs 8 0x53a891a4a981a37191a891a4718387a1))).map Grid.toRows)
private def box17503_14_gram2241_run0 : Option (Grid 11) := box17503_14_gram2241_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2241_run0_eq : (box17503_14_gram2240_left.bind (run row17503Orientation.signs 8 0x53a891a4a981a37191a891a4718387a1)) = box17503_14_gram2241_run0 := by decide +kernel

private theorem box17503_14_gram2241_run : box17503_14_gram2240_left.bind (run row17503Orientation.signs 8 0x53a891a4a981a37191a891a4718387a1) = box17503_14_gram2241_run0 :=
  box17503_14_gram2241_run0_eq

private def box17503_14_gram2241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2241_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram2241_left : Option (Grid 11) := box17503_14_gram2241_leftRows.map Grid.ofRows
private theorem box17503_14_gram2241_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2241_run0 0 0 1 8 (128795131357800) false = box17503_14_gram2241_left := by decide +kernel

private def box17503_14_gram2241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2241_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram2241_right : Option (Grid 11) := box17503_14_gram2241_rightRows.map Grid.ofRows
private theorem box17503_14_gram2241_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2241_run0 0 0 1 8 (128795131357800) true = box17503_14_gram2241_right := by decide +kernel

private def box17503_14_gram2242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2241_left.bind (run row17503Orientation.signs 5 0x903191a4a98193818031))).map Grid.toRows)
private def box17503_14_gram2242_run0 : Option (Grid 11) := box17503_14_gram2242_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2242_run0_eq : (box17503_14_gram2241_left.bind (run row17503Orientation.signs 5 0x903191a4a98193818031)) = box17503_14_gram2242_run0 := by decide +kernel

private theorem box17503_14_gram2242_run : box17503_14_gram2241_left.bind (run row17503Orientation.signs 5 0x903191a4a98193818031) = box17503_14_gram2242_run0 :=
  box17503_14_gram2242_run0_eq

private def box17503_14_gram2242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2242_run0 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram2242_left : Option (Grid 11) := box17503_14_gram2242_leftRows.map Grid.ofRows
private theorem box17503_14_gram2242_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2242_run0 0 0 1 10 (188337404563329) false = box17503_14_gram2242_left := by decide +kernel

private def box17503_14_gram2242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2242_run0 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram2242_right : Option (Grid 11) := box17503_14_gram2242_rightRows.map Grid.ofRows
private theorem box17503_14_gram2242_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2242_run0 0 0 1 10 (188337404563329) true = box17503_14_gram2242_right := by decide +kernel

private def box17503_14_gram2243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2242_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a031))).map Grid.toRows)
private def box17503_14_gram2243_run0 : Option (Grid 11) := box17503_14_gram2243_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2243_run0_eq : (box17503_14_gram2242_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a031)) = box17503_14_gram2243_run0 := by decide +kernel

private theorem box17503_14_gram2243_run : box17503_14_gram2242_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a031) = box17503_14_gram2243_run0 :=
  box17503_14_gram2243_run0_eq

private def box17503_14_gram2243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2243_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram2243_left : Option (Grid 11) := box17503_14_gram2243_leftRows.map Grid.ofRows
private theorem box17503_14_gram2243_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2243_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram2243_left := by decide +kernel

private def box17503_14_gram2243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2243_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram2243_right : Option (Grid 11) := box17503_14_gram2243_rightRows.map Grid.ofRows
private theorem box17503_14_gram2243_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2243_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram2243_right := by decide +kernel

private def box17503_14_gram2244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2243_left.bind (run row17503Orientation.signs 8 0x8490648091a49081a941605291a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_14_gram2244_run0 : Option (Grid 11) := box17503_14_gram2244_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2244_run0_eq : (box17503_14_gram2243_left.bind (run row17503Orientation.signs 8 0x8490648091a49081a941605291a850a886a791a4718387a184a140a1a981a081)) = box17503_14_gram2244_run0 := by decide +kernel

private def box17503_14_gram2244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2244_run0.bind (run row17503Orientation.signs 8 0x8490648091a49081a941605291a850a8))).map Grid.toRows)
private def box17503_14_gram2244_run8 : Option (Grid 11) := box17503_14_gram2244_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2244_run8_eq : (box17503_14_gram2244_run0.bind (run row17503Orientation.signs 8 0x8490648091a49081a941605291a850a8)) = box17503_14_gram2244_run8 := by decide +kernel

private theorem box17503_14_gram2244_run : box17503_14_gram2243_left.bind (run row17503Orientation.signs 16 0x8490648091a49081a941605291a850a886a791a4718387a184a140a1a981a081) = box17503_14_gram2244_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8490648091a49081a941605291a850a886a791a4718387a184a140a1a981a081 box17503_14_gram2244_run0_eq (box17503_14_gram2244_run8_eq)

private def box17503_14_gram2244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2244_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2244_left : Option (Grid 11) := box17503_14_gram2244_leftRows.map Grid.ofRows
private theorem box17503_14_gram2244_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2244_run8 0 0 1 8 (116816701597386) false = box17503_14_gram2244_left := by decide +kernel

private def box17503_14_gram2244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2244_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2244_right : Option (Grid 11) := box17503_14_gram2244_rightRows.map Grid.ofRows
private theorem box17503_14_gram2244_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2244_run8 0 0 1 8 (116816701597386) true = box17503_14_gram2244_right := by decide +kernel

private def box17503_14_gram2245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2244_left.bind (run row17503Orientation.signs 8 0x504250a14081a041849042964096609454a3906260524381908140819271425164802150652053a851a850a891a451a4608454a3a94384a19781a38193814381a08140818031))).map Grid.toRows)
private def box17503_14_gram2245_run0 : Option (Grid 11) := box17503_14_gram2245_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2245_run0_eq : (box17503_14_gram2244_left.bind (run row17503Orientation.signs 8 0x504250a14081a041849042964096609454a3906260524381908140819271425164802150652053a851a850a891a451a4608454a3a94384a19781a38193814381a08140818031)) = box17503_14_gram2245_run0 := by decide +kernel

private def box17503_14_gram2245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2245_run0.bind (run row17503Orientation.signs 8 0x504250a14081a041849042964096609454a3906260524381908140819271425164802150652053a851a850a891a451a4608454a3a943))).map Grid.toRows)
private def box17503_14_gram2245_run8 : Option (Grid 11) := box17503_14_gram2245_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2245_run8_eq : (box17503_14_gram2245_run0.bind (run row17503Orientation.signs 8 0x504250a14081a041849042964096609454a3906260524381908140819271425164802150652053a851a850a891a451a4608454a3a943)) = box17503_14_gram2245_run8 := by decide +kernel

private def box17503_14_gram2245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2245_run8.bind (run row17503Orientation.signs 8 0x504250a14081a041849042964096609454a39062605243819081408192714251648021506520))).map Grid.toRows)
private def box17503_14_gram2245_run16 : Option (Grid 11) := box17503_14_gram2245_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2245_run16_eq : (box17503_14_gram2245_run8.bind (run row17503Orientation.signs 8 0x504250a14081a041849042964096609454a39062605243819081408192714251648021506520)) = box17503_14_gram2245_run16 := by decide +kernel

private def box17503_14_gram2245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2245_run16.bind (run row17503Orientation.signs 8 0x504250a14081a041849042964096609454a390626052))).map Grid.toRows)
private def box17503_14_gram2245_run24 : Option (Grid 11) := box17503_14_gram2245_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2245_run24_eq : (box17503_14_gram2245_run16.bind (run row17503Orientation.signs 8 0x504250a14081a041849042964096609454a390626052)) = box17503_14_gram2245_run24 := by decide +kernel

private def box17503_14_gram2245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2245_run24.bind (run row17503Orientation.signs 3 0x504250a14081))).map Grid.toRows)
private def box17503_14_gram2245_run32 : Option (Grid 11) := box17503_14_gram2245_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2245_run32_eq : (box17503_14_gram2245_run24.bind (run row17503Orientation.signs 3 0x504250a14081)) = box17503_14_gram2245_run32 := by decide +kernel

private theorem box17503_14_gram2245_run : box17503_14_gram2244_left.bind (run row17503Orientation.signs 35 0x504250a14081a041849042964096609454a3906260524381908140819271425164802150652053a851a850a891a451a4608454a3a94384a19781a38193814381a08140818031) = box17503_14_gram2245_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x504250a14081a041849042964096609454a3906260524381908140819271425164802150652053a851a850a891a451a4608454a3a94384a19781a38193814381a08140818031 box17503_14_gram2245_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x504250a14081a041849042964096609454a3906260524381908140819271425164802150652053a851a850a891a451a4608454a3a943 box17503_14_gram2245_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x504250a14081a041849042964096609454a39062605243819081408192714251648021506520 box17503_14_gram2245_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x504250a14081a041849042964096609454a390626052 box17503_14_gram2245_run24_eq (box17503_14_gram2245_run32_eq))))

def box17503_14_gram2245 : Tree 11 := .close 35 0x504250a14081a041849042964096609454a3906260524381908140819271425164802150652053a851a850a891a451a4608454a3a94384a19781a38193814381a08140818031
private theorem box17503_14_gram2245_checked : box17503_14_gram2245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2244_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2245_run (by decide +kernel)

private def box17503_14_gram2246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2244_right.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a8519891a4608495a384a37183a94387a184a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2246_run0 : Option (Grid 11) := box17503_14_gram2246_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2246_run0_eq : (box17503_14_gram2244_right.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a8519891a4608495a384a37183a94387a184a140a19781a38193814381a0818031)) = box17503_14_gram2246_run0 := by decide +kernel

private def box17503_14_gram2246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2246_run0.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a8519891a4608495a384a37183a94387a1))).map Grid.toRows)
private def box17503_14_gram2246_run8 : Option (Grid 11) := box17503_14_gram2246_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2246_run8_eq : (box17503_14_gram2246_run0.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a8519891a4608495a384a37183a94387a1)) = box17503_14_gram2246_run8 := by decide +kernel

private def box17503_14_gram2246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2246_run8.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram2246_run16 : Option (Grid 11) := box17503_14_gram2246_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2246_run16_eq : (box17503_14_gram2246_run8.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a8)) = box17503_14_gram2246_run16 := by decide +kernel

private def box17503_14_gram2246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2246_run16.bind (run row17503Orientation.signs 3 0x906260529081))).map Grid.toRows)
private def box17503_14_gram2246_run24 : Option (Grid 11) := box17503_14_gram2246_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2246_run24_eq : (box17503_14_gram2246_run16.bind (run row17503Orientation.signs 3 0x906260529081)) = box17503_14_gram2246_run24 := by decide +kernel

private theorem box17503_14_gram2246_run : box17503_14_gram2244_right.bind (run row17503Orientation.signs 27 0x906260529081927172512150652075a891a851a850a8519891a4608495a384a37183a94387a184a140a19781a38193814381a0818031) = box17503_14_gram2246_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x906260529081927172512150652075a891a851a850a8519891a4608495a384a37183a94387a184a140a19781a38193814381a0818031 box17503_14_gram2246_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x906260529081927172512150652075a891a851a850a8519891a4608495a384a37183a94387a1 box17503_14_gram2246_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x906260529081927172512150652075a891a851a850a8 box17503_14_gram2246_run16_eq (box17503_14_gram2246_run24_eq)))

def box17503_14_gram2246 : Tree 11 := .close 27 0x906260529081927172512150652075a891a851a850a8519891a4608495a384a37183a94387a184a140a19781a38193814381a0818031
private theorem box17503_14_gram2246_checked : box17503_14_gram2246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2244_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2246_run (by decide +kernel)

def box17503_14_gram2244 : Tree 11 := .split 16 0x8490648091a49081a941605291a850a886a791a4718387a184a140a1a981a081 1 8 (116816701597386) box17503_14_gram2245 box17503_14_gram2246
private theorem box17503_14_gram2244_checked : box17503_14_gram2244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2243_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2244_run box17503_14_gram2244_left_eq box17503_14_gram2244_right_eq box17503_14_gram2245_checked box17503_14_gram2246_checked

private def box17503_14_gram2247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2243_right.bind (run row17503Orientation.signs 4 0x605250a886a784a1))).map Grid.toRows)
private def box17503_14_gram2247_run0 : Option (Grid 11) := box17503_14_gram2247_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2247_run0_eq : (box17503_14_gram2243_right.bind (run row17503Orientation.signs 4 0x605250a886a784a1)) = box17503_14_gram2247_run0 := by decide +kernel

private theorem box17503_14_gram2247_run : box17503_14_gram2243_right.bind (run row17503Orientation.signs 4 0x605250a886a784a1) = box17503_14_gram2247_run0 :=
  box17503_14_gram2247_run0_eq

private def box17503_14_gram2247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2247_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2247_left : Option (Grid 11) := box17503_14_gram2247_leftRows.map Grid.ofRows
private theorem box17503_14_gram2247_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2247_run0 0 0 1 8 (116816701597386) false = box17503_14_gram2247_left := by decide +kernel

private def box17503_14_gram2247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2247_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2247_right : Option (Grid 11) := box17503_14_gram2247_rightRows.map Grid.ofRows
private theorem box17503_14_gram2247_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2247_run0 0 0 1 8 (116816701597386) true = box17503_14_gram2247_right := by decide +kernel

private def box17503_14_gram2248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2247_left.bind (run row17503Orientation.signs 8 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a943605293814381408182a06480a250215093a853a851a850a891a4608484a1a981a381a08140818031))).map Grid.toRows)
private def box17503_14_gram2248_run0 : Option (Grid 11) := box17503_14_gram2248_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2248_run0_eq : (box17503_14_gram2247_left.bind (run row17503Orientation.signs 8 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a943605293814381408182a06480a250215093a853a851a850a891a4608484a1a981a381a08140818031)) = box17503_14_gram2248_run0 := by decide +kernel

private def box17503_14_gram2248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2248_run0.bind (run row17503Orientation.signs 8 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a943605293814381408182a06480a250215093a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram2248_run8 : Option (Grid 11) := box17503_14_gram2248_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2248_run8_eq : (box17503_14_gram2248_run0.bind (run row17503Orientation.signs 8 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a943605293814381408182a06480a250215093a853a851a850a8)) = box17503_14_gram2248_run8 := by decide +kernel

private def box17503_14_gram2248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2248_run8.bind (run row17503Orientation.signs 8 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a9436052938143814081))).map Grid.toRows)
private def box17503_14_gram2248_run16 : Option (Grid 11) := box17503_14_gram2248_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2248_run16_eq : (box17503_14_gram2248_run8.bind (run row17503Orientation.signs 8 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a9436052938143814081)) = box17503_14_gram2248_run16 := by decide +kernel

private def box17503_14_gram2248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2248_run16.bind (run row17503Orientation.signs 8 0x543243818490324042969285906292a182a042a06480a28591a4))).map Grid.toRows)
private def box17503_14_gram2248_run24 : Option (Grid 11) := box17503_14_gram2248_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2248_run24_eq : (box17503_14_gram2248_run16.bind (run row17503Orientation.signs 8 0x543243818490324042969285906292a182a042a06480a28591a4)) = box17503_14_gram2248_run24 := by decide +kernel

private def box17503_14_gram2248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2248_run24.bind (run row17503Orientation.signs 5 0x54324381849032404296))).map Grid.toRows)
private def box17503_14_gram2248_run32 : Option (Grid 11) := box17503_14_gram2248_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2248_run32_eq : (box17503_14_gram2248_run24.bind (run row17503Orientation.signs 5 0x54324381849032404296)) = box17503_14_gram2248_run32 := by decide +kernel

private theorem box17503_14_gram2248_run : box17503_14_gram2247_left.bind (run row17503Orientation.signs 37 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a943605293814381408182a06480a250215093a853a851a850a891a4608484a1a981a381a08140818031) = box17503_14_gram2248_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a943605293814381408182a06480a250215093a853a851a850a891a4608484a1a981a381a08140818031 box17503_14_gram2248_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a943605293814381408182a06480a250215093a853a851a850a8 box17503_14_gram2248_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a9436052938143814081 box17503_14_gram2248_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x543243818490324042969285906292a182a042a06480a28591a4 box17503_14_gram2248_run24_eq (box17503_14_gram2248_run32_eq))))

def box17503_14_gram2248 : Tree 11 := .close 37 0x543243818490324042969285906292a182a042a06480a28591a4608495a354a3a943605293814381408182a06480a250215093a853a851a850a891a4608484a1a981a381a08140818031
private theorem box17503_14_gram2248_checked : box17503_14_gram2248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2247_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2248_run (by decide +kernel)

private def box17503_14_gram2249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2247_right.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a851a850a886a791a495a354a37183a94387a184a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_14_gram2249_run0 : Option (Grid 11) := box17503_14_gram2249_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2249_run0_eq : (box17503_14_gram2247_right.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a851a850a886a791a495a354a37183a94387a184a1a38193814381a08140818031)) = box17503_14_gram2249_run0 := by decide +kernel

private def box17503_14_gram2249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2249_run0.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a851a850a886a791a495a354a37183a943))).map Grid.toRows)
private def box17503_14_gram2249_run8 : Option (Grid 11) := box17503_14_gram2249_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2249_run8_eq : (box17503_14_gram2249_run0.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a851a850a886a791a495a354a37183a943)) = box17503_14_gram2249_run8 := by decide +kernel

private def box17503_14_gram2249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2249_run8.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a8))).map Grid.toRows)
private def box17503_14_gram2249_run16 : Option (Grid 11) := box17503_14_gram2249_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2249_run16_eq : (box17503_14_gram2249_run8.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a8)) = box17503_14_gram2249_run16 := by decide +kernel

private def box17503_14_gram2249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2249_run16.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a943605297819381))).map Grid.toRows)
private def box17503_14_gram2249_run24 : Option (Grid 11) := box17503_14_gram2249_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2249_run24_eq : (box17503_14_gram2249_run16.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a943605297819381)) = box17503_14_gram2249_run24 := by decide +kernel

private def box17503_14_gram2249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2249_run24.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271))).map Grid.toRows)
private def box17503_14_gram2249_run32 : Option (Grid 11) := box17503_14_gram2249_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2249_run32_eq : (box17503_14_gram2249_run24.bind (run row17503Orientation.signs 8 0x90525042953293819081408192318490938091803240429690629271)) = box17503_14_gram2249_run32 := by decide +kernel

private def box17503_14_gram2249_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2249_run32.bind (run row17503Orientation.signs 6 0x905250429532938190814081))).map Grid.toRows)
private def box17503_14_gram2249_run40 : Option (Grid 11) := box17503_14_gram2249_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2249_run40_eq : (box17503_14_gram2249_run32.bind (run row17503Orientation.signs 6 0x905250429532938190814081)) = box17503_14_gram2249_run40 := by decide +kernel

private theorem box17503_14_gram2249_run : box17503_14_gram2247_right.bind (run row17503Orientation.signs 46 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a851a850a886a791a495a354a37183a94387a184a1a38193814381a08140818031) = box17503_14_gram2249_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a851a850a886a791a495a354a37183a94387a184a1a38193814381a08140818031 box17503_14_gram2249_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a851a850a886a791a495a354a37183a943 box17503_14_gram2249_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a8 box17503_14_gram2249_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a943605297819381 box17503_14_gram2249_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x90525042953293819081408192318490938091803240429690629271 box17503_14_gram2249_run32_eq (box17503_14_gram2249_run40_eq)))))

def box17503_14_gram2249 : Tree 11 := .close 46 0x90525042953293819081408192318490938091803240429690629271648095a891a46084a94360529781938143819081408142516480215053a891a851a850a886a791a495a354a37183a94387a184a1a38193814381a08140818031
private theorem box17503_14_gram2249_checked : box17503_14_gram2249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2247_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2249_run (by decide +kernel)

def box17503_14_gram2247 : Tree 11 := .split 4 0x605250a886a784a1 1 8 (116816701597386) box17503_14_gram2248 box17503_14_gram2249
private theorem box17503_14_gram2247_checked : box17503_14_gram2247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2243_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2247_run box17503_14_gram2247_left_eq box17503_14_gram2247_right_eq box17503_14_gram2248_checked box17503_14_gram2249_checked

def box17503_14_gram2243 : Tree 11 := .split 4 0x51a454a151a4a031 8 10 (-89710961707705) box17503_14_gram2244 box17503_14_gram2247
private theorem box17503_14_gram2243_checked : box17503_14_gram2243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2242_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2243_run box17503_14_gram2243_left_eq box17503_14_gram2243_right_eq box17503_14_gram2244_checked box17503_14_gram2247_checked

private def box17503_14_gram2250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2242_right.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a94393814381a37184a082a0648053a891a850a886a791a4718387a184a140a1a981a081a371a271a031))).map Grid.toRows)
private def box17503_14_gram2250_run0 : Option (Grid 11) := box17503_14_gram2250_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2250_run0_eq : (box17503_14_gram2242_right.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a94393814381a37184a082a0648053a891a850a886a791a4718387a184a140a1a981a081a371a271a031)) = box17503_14_gram2250_run0 := by decide +kernel

private def box17503_14_gram2250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2250_run0.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a94393814381a37184a082a0648053a891a850a886a791a47183))).map Grid.toRows)
private def box17503_14_gram2250_run8 : Option (Grid 11) := box17503_14_gram2250_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2250_run8_eq : (box17503_14_gram2250_run0.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a94393814381a37184a082a0648053a891a850a886a791a47183)) = box17503_14_gram2250_run8 := by decide +kernel

private def box17503_14_gram2250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2250_run8.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a94393814381a37184a0))).map Grid.toRows)
private def box17503_14_gram2250_run16 : Option (Grid 11) := box17503_14_gram2250_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2250_run16_eq : (box17503_14_gram2250_run8.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a94393814381a37184a0)) = box17503_14_gram2250_run16 := by decide +kernel

private def box17503_14_gram2250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2250_run16.bind (run row17503Orientation.signs 4 0xa085504242a04296))).map Grid.toRows)
private def box17503_14_gram2250_run24 : Option (Grid 11) := box17503_14_gram2250_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2250_run24_eq : (box17503_14_gram2250_run16.bind (run row17503Orientation.signs 4 0xa085504242a04296)) = box17503_14_gram2250_run24 := by decide +kernel

private theorem box17503_14_gram2250_run : box17503_14_gram2242_right.bind (run row17503Orientation.signs 28 0xa085504242a04296928595a354a3a94393814381a37184a082a0648053a891a850a886a791a4718387a184a140a1a981a081a371a271a031) = box17503_14_gram2250_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa085504242a04296928595a354a3a94393814381a37184a082a0648053a891a850a886a791a4718387a184a140a1a981a081a371a271a031 box17503_14_gram2250_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa085504242a04296928595a354a3a94393814381a37184a082a0648053a891a850a886a791a47183 box17503_14_gram2250_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa085504242a04296928595a354a3a94393814381a37184a0 box17503_14_gram2250_run16_eq (box17503_14_gram2250_run24_eq)))

def box17503_14_gram2250 : Tree 11 := .close 28 0xa085504242a04296928595a354a3a94393814381a37184a082a0648053a891a850a886a791a4718387a184a140a1a981a081a371a271a031
private theorem box17503_14_gram2250_checked : box17503_14_gram2250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2242_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2250_run (by decide +kernel)

def box17503_14_gram2242 : Tree 11 := .split 5 0x903191a4a98193818031 1 10 (188337404563329) box17503_14_gram2243 box17503_14_gram2250
private theorem box17503_14_gram2242_checked : box17503_14_gram2242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2241_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2242_run box17503_14_gram2242_left_eq box17503_14_gram2242_right_eq box17503_14_gram2243_checked box17503_14_gram2250_checked

private def box17503_14_gram2251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2241_right.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371a941a031903191a861a886a791a451a4a1837183518387a1a9819381a0818031))).map Grid.toRows)
private def box17503_14_gram2251_run0 : Option (Grid 11) := box17503_14_gram2251_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2251_run0_eq : (box17503_14_gram2241_right.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371a941a031903191a861a886a791a451a4a1837183518387a1a9819381a0818031)) = box17503_14_gram2251_run0 := by decide +kernel

private def box17503_14_gram2251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2251_run0.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371a941a031903191a861a886a791a451a4))).map Grid.toRows)
private def box17503_14_gram2251_run8 : Option (Grid 11) := box17503_14_gram2251_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2251_run8_eq : (box17503_14_gram2251_run0.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371a941a031903191a861a886a791a451a4)) = box17503_14_gram2251_run8 := by decide +kernel

private def box17503_14_gram2251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2251_run8.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371))).map Grid.toRows)
private def box17503_14_gram2251_run16 : Option (Grid 11) := box17503_14_gram2251_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2251_run16_eq : (box17503_14_gram2251_run8.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371)) = box17503_14_gram2251_run16 := by decide +kernel

private def box17503_14_gram2251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2251_run16.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a4))).map Grid.toRows)
private def box17503_14_gram2251_run24 : Option (Grid 11) := box17503_14_gram2251_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2251_run24_eq : (box17503_14_gram2251_run16.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a4)) = box17503_14_gram2251_run24 := by decide +kernel

private def box17503_14_gram2251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2251_run24.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941))).map Grid.toRows)
private def box17503_14_gram2251_run32 : Option (Grid 11) := box17503_14_gram2251_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2251_run32_eq : (box17503_14_gram2251_run24.bind (run row17503Orientation.signs 8 0x6194648051a454a3605284a140a1849197814381867191a46194a941)) = box17503_14_gram2251_run32 := by decide +kernel

private def box17503_14_gram2251_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2251_run32.bind (run row17503Orientation.signs 6 0x6194648051a454a3605284a1))).map Grid.toRows)
private def box17503_14_gram2251_run40 : Option (Grid 11) := box17503_14_gram2251_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2251_run40_eq : (box17503_14_gram2251_run32.bind (run row17503Orientation.signs 6 0x6194648051a454a3605284a1)) = box17503_14_gram2251_run40 := by decide +kernel

private theorem box17503_14_gram2251_run : box17503_14_gram2241_right.bind (run row17503Orientation.signs 46 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371a941a031903191a861a886a791a451a4a1837183518387a1a9819381a0818031) = box17503_14_gram2251_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371a941a031903191a861a886a791a451a4a1837183518387a1a9819381a0818031 box17503_14_gram2251_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371a941a031903191a861a886a791a451a4 box17503_14_gram2251_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371 box17503_14_gram2251_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a4 box17503_14_gram2251_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x6194648051a454a3605284a140a1849197814381867191a46194a941 box17503_14_gram2251_run32_eq (box17503_14_gram2251_run40_eq)))))

private def box17503_14_gram2251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2251_run40 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram2251_left : Option (Grid 11) := box17503_14_gram2251_leftRows.map Grid.ofRows
private theorem box17503_14_gram2251_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2251_run40 0 0 8 10 (-89710961707705) false = box17503_14_gram2251_left := by decide +kernel

private def box17503_14_gram2251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2251_run40 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram2251_right : Option (Grid 11) := box17503_14_gram2251_rightRows.map Grid.ofRows
private theorem box17503_14_gram2251_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2251_run40 0 0 8 10 (-89710961707705) true = box17503_14_gram2251_right := by decide +kernel

private def box17503_14_gram2252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2251_left.bind (run row17503Orientation.signs 8 0x931090626052938160819271726172512150652075a891a861a851a850a886a7608487a184a1a081))).map Grid.toRows)
private def box17503_14_gram2252_run0 : Option (Grid 11) := box17503_14_gram2252_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2252_run0_eq : (box17503_14_gram2251_left.bind (run row17503Orientation.signs 8 0x931090626052938160819271726172512150652075a891a861a851a850a886a7608487a184a1a081)) = box17503_14_gram2252_run0 := by decide +kernel

private def box17503_14_gram2252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2252_run0.bind (run row17503Orientation.signs 8 0x931090626052938160819271726172512150652075a891a8))).map Grid.toRows)
private def box17503_14_gram2252_run8 : Option (Grid 11) := box17503_14_gram2252_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2252_run8_eq : (box17503_14_gram2252_run0.bind (run row17503Orientation.signs 8 0x931090626052938160819271726172512150652075a891a8)) = box17503_14_gram2252_run8 := by decide +kernel

private def box17503_14_gram2252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2252_run8.bind (run row17503Orientation.signs 4 0x9310906260529381))).map Grid.toRows)
private def box17503_14_gram2252_run16 : Option (Grid 11) := box17503_14_gram2252_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2252_run16_eq : (box17503_14_gram2252_run8.bind (run row17503Orientation.signs 4 0x9310906260529381)) = box17503_14_gram2252_run16 := by decide +kernel

private theorem box17503_14_gram2252_run : box17503_14_gram2251_left.bind (run row17503Orientation.signs 20 0x931090626052938160819271726172512150652075a891a861a851a850a886a7608487a184a1a081) = box17503_14_gram2252_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x931090626052938160819271726172512150652075a891a861a851a850a886a7608487a184a1a081 box17503_14_gram2252_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x931090626052938160819271726172512150652075a891a8 box17503_14_gram2252_run8_eq (box17503_14_gram2252_run16_eq))

def box17503_14_gram2252 : Tree 11 := .close 20 0x931090626052938160819271726172512150652075a891a861a851a850a886a7608487a184a1a081
private theorem box17503_14_gram2252_checked : box17503_14_gram2252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2251_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2252_run (by decide +kernel)

private def box17503_14_gram2253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2251_right.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a14381a371a271927172514251a941a0316480215075a891a850a86084a1838671))).map Grid.toRows)
private def box17503_14_gram2253_run0 : Option (Grid 11) := box17503_14_gram2253_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2253_run0_eq : (box17503_14_gram2251_right.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a14381a371a271927172514251a941a0316480215075a891a850a86084a1838671)) = box17503_14_gram2253_run0 := by decide +kernel

private def box17503_14_gram2253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2253_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a14381a371a271927172514251a941a031))).map Grid.toRows)
private def box17503_14_gram2253_run8 : Option (Grid 11) := box17503_14_gram2253_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2253_run8_eq : (box17503_14_gram2253_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a14381a371a271927172514251a941a031)) = box17503_14_gram2253_run8 := by decide +kernel

private def box17503_14_gram2253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2253_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a1))).map Grid.toRows)
private def box17503_14_gram2253_run16 : Option (Grid 11) := box17503_14_gram2253_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2253_run16_eq : (box17503_14_gram2253_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a1)) = box17503_14_gram2253_run16 := by decide +kernel

private def box17503_14_gram2253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2253_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a25393814381))).map Grid.toRows)
private def box17503_14_gram2253_run24 : Option (Grid 11) := box17503_14_gram2253_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2253_run24_eq : (box17503_14_gram2253_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a25393814381)) = box17503_14_gram2253_run24 := by decide +kernel

private def box17503_14_gram2253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2253_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_14_gram2253_run32 : Option (Grid 11) := box17503_14_gram2253_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2253_run32_eq : (box17503_14_gram2253_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_14_gram2253_run32 := by decide +kernel

private theorem box17503_14_gram2253_run : box17503_14_gram2251_right.bind (run row17503Orientation.signs 33 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a14381a371a271927172514251a941a0316480215075a891a850a86084a1838671) = box17503_14_gram2253_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a14381a371a271927172514251a941a0316480215075a891a850a86084a1838671 box17503_14_gram2253_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a14381a371a271927172514251a941a031 box17503_14_gram2253_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a1 box17503_14_gram2253_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a9a28521a482a342a3a25393814381 box17503_14_gram2253_run24_eq (box17503_14_gram2253_run32_eq))))

def box17503_14_gram2253 : Tree 11 := .close 33 0x312032a9a28521a482a342a3a25393814381a941324053a8429691a484a384a140a14381a371a271927172514251a941a0316480215075a891a850a86084a1838671
private theorem box17503_14_gram2253_checked : box17503_14_gram2253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2251_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2253_run (by decide +kernel)

def box17503_14_gram2251 : Tree 11 := .split 46 0x6194648051a454a3605284a140a1849197814381867191a46194a941a0318490648053a850a8519891a450a495a3a18384a154a140a193819081a371a941a031903191a861a886a791a451a4a1837183518387a1a9819381a0818031 8 10 (-89710961707705) box17503_14_gram2252 box17503_14_gram2253
private theorem box17503_14_gram2251_checked : box17503_14_gram2251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2241_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2251_run box17503_14_gram2251_left_eq box17503_14_gram2251_right_eq box17503_14_gram2252_checked box17503_14_gram2253_checked

def box17503_14_gram2241 : Tree 11 := .split 8 0x53a891a4a981a37191a891a4718387a1 1 8 (128795131357800) box17503_14_gram2242 box17503_14_gram2251
theorem box17503_14_gram2241_checked : box17503_14_gram2241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2240_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2241_run box17503_14_gram2241_left_eq box17503_14_gram2241_right_eq box17503_14_gram2242_checked box17503_14_gram2251_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
