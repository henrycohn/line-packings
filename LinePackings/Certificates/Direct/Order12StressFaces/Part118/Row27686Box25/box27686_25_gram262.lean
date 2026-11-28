module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram164_right.bind (run row27686Orientation.signs 5 0x80a3a03175a3a351a931))).map Grid.toRows)
private def box27686_25_gram262_run0 : Option (Grid 12) := box27686_25_gram262_run0Rows.map Grid.ofRows
private theorem box27686_25_gram262_run0_eq : (box27686_25_gram164_right.bind (run row27686Orientation.signs 5 0x80a3a03175a3a351a931)) = box27686_25_gram262_run0 := by decide +kernel

private theorem box27686_25_gram262_run : box27686_25_gram164_right.bind (run row27686Orientation.signs 5 0x80a3a03175a3a351a931) = box27686_25_gram262_run0 :=
  box27686_25_gram262_run0_eq

private def box27686_25_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram262_run0 0 0 1 7 (-161237282399499) false).map Grid.toRows)
private def box27686_25_gram262_left : Option (Grid 12) := box27686_25_gram262_leftRows.map Grid.ofRows
private theorem box27686_25_gram262_left_eq : splitChild? row27686Orientation.signs box27686_25_gram262_run0 0 0 1 7 (-161237282399499) false = box27686_25_gram262_left := by decide +kernel

private def box27686_25_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram262_run0 0 0 1 7 (-161237282399499) true).map Grid.toRows)
private def box27686_25_gram262_right : Option (Grid 12) := box27686_25_gram262_rightRows.map Grid.ofRows
private theorem box27686_25_gram262_right_eq : splitChild? row27686Orientation.signs box27686_25_gram262_run0 0 0 1 7 (-161237282399499) true = box27686_25_gram262_right := by decide +kernel

private def box27686_25_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram262_left.bind (run row27686Orientation.signs 15 0x73a8a37575a38793a351735175319870974053a771a587a3735175317031))).map Grid.toRows)
private def box27686_25_gram263_run0 : Option (Grid 12) := box27686_25_gram263_run0Rows.map Grid.ofRows
private theorem box27686_25_gram263_run0_eq : (box27686_25_gram262_left.bind (run row27686Orientation.signs 15 0x73a8a37575a38793a351735175319870974053a771a587a3735175317031)) = box27686_25_gram263_run0 := by decide +kernel

private theorem box27686_25_gram263_run : box27686_25_gram262_left.bind (run row27686Orientation.signs 15 0x73a8a37575a38793a351735175319870974053a771a587a3735175317031) = box27686_25_gram263_run0 :=
  box27686_25_gram263_run0_eq

def box27686_25_gram263 : Tree 12 := .close 15 0x73a8a37575a38793a351735175319870974053a771a587a3735175317031
private theorem box27686_25_gram263_checked : box27686_25_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram262_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram263_run (by decide +kernel)

private def box27686_25_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram262_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_25_gram264_run0 : Option (Grid 12) := box27686_25_gram264_run0Rows.map Grid.ofRows
private theorem box27686_25_gram264_run0_eq : (box27686_25_gram262_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_25_gram264_run0 := by decide +kernel

private theorem box27686_25_gram264_run : box27686_25_gram262_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_25_gram264_run0 :=
  box27686_25_gram264_run0_eq

private def box27686_25_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram264_run0 0 0 3 7 (-3928857833464) false).map Grid.toRows)
private def box27686_25_gram264_left : Option (Grid 12) := box27686_25_gram264_leftRows.map Grid.ofRows
private theorem box27686_25_gram264_left_eq : splitChild? row27686Orientation.signs box27686_25_gram264_run0 0 0 3 7 (-3928857833464) false = box27686_25_gram264_left := by decide +kernel

private def box27686_25_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram264_run0 0 0 3 7 (-3928857833464) true).map Grid.toRows)
private def box27686_25_gram264_right : Option (Grid 12) := box27686_25_gram264_rightRows.map Grid.ofRows
private theorem box27686_25_gram264_right_eq : splitChild? row27686Orientation.signs box27686_25_gram264_run0 0 0 3 7 (-3928857833464) true = box27686_25_gram264_right := by decide +kernel

private theorem box27686_25_gram265_run : box27686_25_gram264_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram264_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram264_left

private def box27686_25_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram264_left 0 0 1 10 (185908604231444) false).map Grid.toRows)
private def box27686_25_gram265_left : Option (Grid 12) := box27686_25_gram265_leftRows.map Grid.ofRows
private theorem box27686_25_gram265_left_eq : splitChild? row27686Orientation.signs box27686_25_gram264_left 0 0 1 10 (185908604231444) false = box27686_25_gram265_left := by decide +kernel

private def box27686_25_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram264_left 0 0 1 10 (185908604231444) true).map Grid.toRows)
private def box27686_25_gram265_right : Option (Grid 12) := box27686_25_gram265_rightRows.map Grid.ofRows
private theorem box27686_25_gram265_right_eq : splitChild? row27686Orientation.signs box27686_25_gram264_left 0 0 1 10 (185908604231444) true = box27686_25_gram265_right := by decide +kernel

private def box27686_25_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram265_left.bind (run row27686Orientation.signs 2 0x87a381a3))).map Grid.toRows)
private def box27686_25_gram266_run0 : Option (Grid 12) := box27686_25_gram266_run0Rows.map Grid.ofRows
private theorem box27686_25_gram266_run0_eq : (box27686_25_gram265_left.bind (run row27686Orientation.signs 2 0x87a381a3)) = box27686_25_gram266_run0 := by decide +kernel

private theorem box27686_25_gram266_run : box27686_25_gram265_left.bind (run row27686Orientation.signs 2 0x87a381a3) = box27686_25_gram266_run0 :=
  box27686_25_gram266_run0_eq

private def box27686_25_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram266_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram266_left : Option (Grid 12) := box27686_25_gram266_leftRows.map Grid.ofRows
private theorem box27686_25_gram266_left_eq : splitChild? row27686Orientation.signs box27686_25_gram266_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram266_left := by decide +kernel

private def box27686_25_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram266_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram266_right : Option (Grid 12) := box27686_25_gram266_rightRows.map Grid.ofRows
private theorem box27686_25_gram266_right_eq : splitChild? row27686Orientation.signs box27686_25_gram266_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram266_right := by decide +kernel

private def box27686_25_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram266_left.bind (run row27686Orientation.signs 16 0x98409740879384939073847140319870a940974075a184a1a471437197417031))).map Grid.toRows)
private def box27686_25_gram267_run0 : Option (Grid 12) := box27686_25_gram267_run0Rows.map Grid.ofRows
private theorem box27686_25_gram267_run0_eq : (box27686_25_gram266_left.bind (run row27686Orientation.signs 16 0x98409740879384939073847140319870a940974075a184a1a471437197417031)) = box27686_25_gram267_run0 := by decide +kernel

private theorem box27686_25_gram267_run : box27686_25_gram266_left.bind (run row27686Orientation.signs 16 0x98409740879384939073847140319870a940974075a184a1a471437197417031) = box27686_25_gram267_run0 :=
  box27686_25_gram267_run0_eq

private def box27686_25_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram267_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram267_left : Option (Grid 12) := box27686_25_gram267_leftRows.map Grid.ofRows
private theorem box27686_25_gram267_left_eq : splitChild? row27686Orientation.signs box27686_25_gram267_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram267_left := by decide +kernel

private def box27686_25_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram267_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram267_right : Option (Grid 12) := box27686_25_gram267_rightRows.map Grid.ofRows
private theorem box27686_25_gram267_right_eq : splitChild? row27686Orientation.signs box27686_25_gram267_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram267_right := by decide +kernel

private def box27686_25_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram267_left.bind (run row27686Orientation.signs 30 0xb197b1757194917475b397a391a3b783b573b173b753b3a9a9b8b7a8ba988793a973ba819740b198b193987340319740b39887a39873917343717031))).map Grid.toRows)
private def box27686_25_gram268_run0 : Option (Grid 12) := box27686_25_gram268_run0Rows.map Grid.ofRows
private theorem box27686_25_gram268_run0_eq : (box27686_25_gram267_left.bind (run row27686Orientation.signs 30 0xb197b1757194917475b397a391a3b783b573b173b753b3a9a9b8b7a8ba988793a973ba819740b198b193987340319740b39887a39873917343717031)) = box27686_25_gram268_run0 := by decide +kernel

private theorem box27686_25_gram268_run : box27686_25_gram267_left.bind (run row27686Orientation.signs 30 0xb197b1757194917475b397a391a3b783b573b173b753b3a9a9b8b7a8ba988793a973ba819740b198b193987340319740b39887a39873917343717031) = box27686_25_gram268_run0 :=
  box27686_25_gram268_run0_eq

def box27686_25_gram268 : Tree 12 := .close 30 0xb197b1757194917475b397a391a3b783b573b173b753b3a9a9b8b7a8ba988793a973ba819740b198b193987340319740b39887a39873917343717031
private theorem box27686_25_gram268_checked : box27686_25_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram267_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram268_run (by decide +kernel)

private def box27686_25_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram267_right.bind (run row27686Orientation.signs 32 0x97b575b375a3b793b5739573b7535371a341a4909740b3a9a9b895b8b7a8ba9885a7b37575a3a983a9739873b5738573a0739073ba81b781a3514031b7a8b198437587a375a381a38793b193ba839873917354715371a3519740b39887a375a398739073537175317031))).map Grid.toRows)
private def box27686_25_gram269_run0 : Option (Grid 12) := box27686_25_gram269_run0Rows.map Grid.ofRows
private theorem box27686_25_gram269_run0_eq : (box27686_25_gram267_right.bind (run row27686Orientation.signs 32 0x97b575b375a3b793b5739573b7535371a341a4909740b3a9a9b895b8b7a8ba9885a7b37575a3a983a9739873b5738573a0739073ba81b781a3514031b7a8b198437587a375a381a38793b193ba839873917354715371a3519740b39887a375a398739073537175317031)) = box27686_25_gram269_run0 := by decide +kernel

private def box27686_25_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram269_run0.bind (run row27686Orientation.signs 21 0x97b575b375a3b793b5739573b7535371a341a4909740b3a9a9b895b8b7a8ba9885a7b37575a3a983a973))).map Grid.toRows)
private def box27686_25_gram269_run32 : Option (Grid 12) := box27686_25_gram269_run32Rows.map Grid.ofRows
private theorem box27686_25_gram269_run32_eq : (box27686_25_gram269_run0.bind (run row27686Orientation.signs 21 0x97b575b375a3b793b5739573b7535371a341a4909740b3a9a9b895b8b7a8ba9885a7b37575a3a983a973)) = box27686_25_gram269_run32 := by decide +kernel

private theorem box27686_25_gram269_run : box27686_25_gram267_right.bind (run row27686Orientation.signs 53 0x97b575b375a3b793b5739573b7535371a341a4909740b3a9a9b895b8b7a8ba9885a7b37575a3a983a9739873b5738573a0739073ba81b781a3514031b7a8b198437587a375a381a38793b193ba839873917354715371a3519740b39887a375a398739073537175317031) = box27686_25_gram269_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x97b575b375a3b793b5739573b7535371a341a4909740b3a9a9b895b8b7a8ba9885a7b37575a3a983a9739873b5738573a0739073ba81b781a3514031b7a8b198437587a375a381a38793b193ba839873917354715371a3519740b39887a375a398739073537175317031 box27686_25_gram269_run0_eq (box27686_25_gram269_run32_eq)

def box27686_25_gram269 : Tree 12 := .close 53 0x97b575b375a3b793b5739573b7535371a341a4909740b3a9a9b895b8b7a8ba9885a7b37575a3a983a9739873b5738573a0739073ba81b781a3514031b7a8b198437587a375a381a38793b193ba839873917354715371a3519740b39887a375a398739073537175317031
private theorem box27686_25_gram269_checked : box27686_25_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram269_run (by decide +kernel)

def box27686_25_gram267 : Tree 12 := .split 16 0x98409740879384939073847140319870a940974075a184a1a471437197417031 3 7 (-15735491598025) box27686_25_gram268 box27686_25_gram269
private theorem box27686_25_gram267_checked : box27686_25_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram266_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram267_run box27686_25_gram267_left_eq box27686_25_gram267_right_eq box27686_25_gram268_checked box27686_25_gram269_checked

private def box27686_25_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram266_right.bind (run row27686Orientation.signs 10 0x9840849384719741981084a7914387a1a4714371))).map Grid.toRows)
private def box27686_25_gram270_run0 : Option (Grid 12) := box27686_25_gram270_run0Rows.map Grid.ofRows
private theorem box27686_25_gram270_run0_eq : (box27686_25_gram266_right.bind (run row27686Orientation.signs 10 0x9840849384719741981084a7914387a1a4714371)) = box27686_25_gram270_run0 := by decide +kernel

private theorem box27686_25_gram270_run : box27686_25_gram266_right.bind (run row27686Orientation.signs 10 0x9840849384719741981084a7914387a1a4714371) = box27686_25_gram270_run0 :=
  box27686_25_gram270_run0_eq

private def box27686_25_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram270_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram270_left : Option (Grid 12) := box27686_25_gram270_leftRows.map Grid.ofRows
private theorem box27686_25_gram270_left_eq : splitChild? row27686Orientation.signs box27686_25_gram270_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram270_left := by decide +kernel

private def box27686_25_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram270_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram270_right : Option (Grid 12) := box27686_25_gram270_rightRows.map Grid.ofRows
private theorem box27686_25_gram270_right_eq : splitChild? row27686Orientation.signs box27686_25_gram270_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram270_right := by decide +kernel

private def box27686_25_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram270_left.bind (run row27686Orientation.signs 32 0xa031a3b9b375b793a9319740b3a9b3757094917497a3b783a973b573a341a490b3a9a9b8b7a8ba989073ba81b1988793b1939783a9739873917375a19740b39887a3a9839873a173a0739073a3714371a03170314031974087a375a371a3a37143717031))).map Grid.toRows)
private def box27686_25_gram271_run0 : Option (Grid 12) := box27686_25_gram271_run0Rows.map Grid.ofRows
private theorem box27686_25_gram271_run0_eq : (box27686_25_gram270_left.bind (run row27686Orientation.signs 32 0xa031a3b9b375b793a9319740b3a9b3757094917497a3b783a973b573a341a490b3a9a9b8b7a8ba989073ba81b1988793b1939783a9739873917375a19740b39887a3a9839873a173a0739073a3714371a03170314031974087a375a371a3a37143717031)) = box27686_25_gram271_run0 := by decide +kernel

private def box27686_25_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram271_run0.bind (run row27686Orientation.signs 18 0xa031a3b9b375b793a9319740b3a9b3757094917497a3b783a973b573a341a490b3a9a9b8))).map Grid.toRows)
private def box27686_25_gram271_run32 : Option (Grid 12) := box27686_25_gram271_run32Rows.map Grid.ofRows
private theorem box27686_25_gram271_run32_eq : (box27686_25_gram271_run0.bind (run row27686Orientation.signs 18 0xa031a3b9b375b793a9319740b3a9b3757094917497a3b783a973b573a341a490b3a9a9b8)) = box27686_25_gram271_run32 := by decide +kernel

private theorem box27686_25_gram271_run : box27686_25_gram270_left.bind (run row27686Orientation.signs 50 0xa031a3b9b375b793a9319740b3a9b3757094917497a3b783a973b573a341a490b3a9a9b8b7a8ba989073ba81b1988793b1939783a9739873917375a19740b39887a3a9839873a173a0739073a3714371a03170314031974087a375a371a3a37143717031) = box27686_25_gram271_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa031a3b9b375b793a9319740b3a9b3757094917497a3b783a973b573a341a490b3a9a9b8b7a8ba989073ba81b1988793b1939783a9739873917375a19740b39887a3a9839873a173a0739073a3714371a03170314031974087a375a371a3a37143717031 box27686_25_gram271_run0_eq (box27686_25_gram271_run32_eq)

def box27686_25_gram271 : Tree 12 := .close 50 0xa031a3b9b375b793a9319740b3a9b3757094917497a3b783a973b573a341a490b3a9a9b8b7a8ba989073ba81b1988793b1939783a9739873917375a19740b39887a3a9839873a173a0739073a3714371a03170314031974087a375a371a3a37143717031
private theorem box27686_25_gram271_checked : box27686_25_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram270_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram271_run (by decide +kernel)

private def box27686_25_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram270_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_25_gram272_run0 : Option (Grid 12) := box27686_25_gram272_run0Rows.map Grid.ofRows
private theorem box27686_25_gram272_run0_eq : (box27686_25_gram270_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_25_gram272_run0 := by decide +kernel

private theorem box27686_25_gram272_run : box27686_25_gram270_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_25_gram272_run0 :=
  box27686_25_gram272_run0_eq

private def box27686_25_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram272_run0 0 0 1 10 (174567631382846) false).map Grid.toRows)
private def box27686_25_gram272_left : Option (Grid 12) := box27686_25_gram272_leftRows.map Grid.ofRows
private theorem box27686_25_gram272_left_eq : splitChild? row27686Orientation.signs box27686_25_gram272_run0 0 0 1 10 (174567631382846) false = box27686_25_gram272_left := by decide +kernel

private def box27686_25_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram272_run0 0 0 1 10 (174567631382846) true).map Grid.toRows)
private def box27686_25_gram272_right : Option (Grid 12) := box27686_25_gram272_rightRows.map Grid.ofRows
private theorem box27686_25_gram272_right_eq : splitChild? row27686Orientation.signs box27686_25_gram272_run0 0 0 1 10 (174567631382846) true = box27686_25_gram272_right := by decide +kernel

private def box27686_25_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram272_left.bind (run row27686Orientation.signs 10 0xb193b3989873974090739740978387a3a341a471))).map Grid.toRows)
private def box27686_25_gram273_run0 : Option (Grid 12) := box27686_25_gram273_run0Rows.map Grid.ofRows
private theorem box27686_25_gram273_run0_eq : (box27686_25_gram272_left.bind (run row27686Orientation.signs 10 0xb193b3989873974090739740978387a3a341a471)) = box27686_25_gram273_run0 := by decide +kernel

private theorem box27686_25_gram273_run : box27686_25_gram272_left.bind (run row27686Orientation.signs 10 0xb193b3989873974090739740978387a3a341a471) = box27686_25_gram273_run0 :=
  box27686_25_gram273_run0_eq

private def box27686_25_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram273_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram273_left : Option (Grid 12) := box27686_25_gram273_leftRows.map Grid.ofRows
private theorem box27686_25_gram273_left_eq : splitChild? row27686Orientation.signs box27686_25_gram273_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram273_left := by decide +kernel

private def box27686_25_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram273_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram273_right : Option (Grid 12) := box27686_25_gram273_rightRows.map Grid.ofRows
private theorem box27686_25_gram273_right_eq : splitChild? row27686Orientation.signs box27686_25_gram273_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram273_right := by decide +kernel

private def box27686_25_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram273_left.bind (run row27686Orientation.signs 28 0xb793b753b3a9a9b8b7a8b375a9739873ba81b7819740b7a8b19881a38793b193a98398739173ba8153714031974087a3907375a1a3717031))).map Grid.toRows)
private def box27686_25_gram274_run0 : Option (Grid 12) := box27686_25_gram274_run0Rows.map Grid.ofRows
private theorem box27686_25_gram274_run0_eq : (box27686_25_gram273_left.bind (run row27686Orientation.signs 28 0xb793b753b3a9a9b8b7a8b375a9739873ba81b7819740b7a8b19881a38793b193a98398739173ba8153714031974087a3907375a1a3717031)) = box27686_25_gram274_run0 := by decide +kernel

private theorem box27686_25_gram274_run : box27686_25_gram273_left.bind (run row27686Orientation.signs 28 0xb793b753b3a9a9b8b7a8b375a9739873ba81b7819740b7a8b19881a38793b193a98398739173ba8153714031974087a3907375a1a3717031) = box27686_25_gram274_run0 :=
  box27686_25_gram274_run0_eq

def box27686_25_gram274 : Tree 12 := .close 28 0xb793b753b3a9a9b8b7a8b375a9739873ba81b7819740b7a8b19881a38793b193a98398739173ba8153714031974087a3907375a1a3717031
private theorem box27686_25_gram274_checked : box27686_25_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram273_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram274_run (by decide +kernel)

private def box27686_25_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram273_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81a940b398b19881a390a3b193a9839873a341a03140313270a9409740b3a89173a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram275_run0 : Option (Grid 12) := box27686_25_gram275_run0Rows.map Grid.ofRows
private theorem box27686_25_gram275_run0_eq : (box27686_25_gram273_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81a940b398b19881a390a3b193a9839873a341a03140313270a9409740b3a89173a073907375a1a471a37143717031)) = box27686_25_gram275_run0 := by decide +kernel

private def box27686_25_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram275_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_25_gram275_run32 : Option (Grid 12) := box27686_25_gram275_run32Rows.map Grid.ofRows
private theorem box27686_25_gram275_run32_eq : (box27686_25_gram275_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_25_gram275_run32 := by decide +kernel

private theorem box27686_25_gram275_run : box27686_25_gram273_right.bind (run row27686Orientation.signs 33 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81a940b398b19881a390a3b193a9839873a341a03140313270a9409740b3a89173a073907375a1a471a37143717031) = box27686_25_gram275_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81a940b398b19881a390a3b193a9839873a341a03140313270a9409740b3a89173a073907375a1a471a37143717031 box27686_25_gram275_run0_eq (box27686_25_gram275_run32_eq)

def box27686_25_gram275 : Tree 12 := .close 33 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81a940b398b19881a390a3b193a9839873a341a03140313270a9409740b3a89173a073907375a1a471a37143717031
private theorem box27686_25_gram275_checked : box27686_25_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram275_run (by decide +kernel)

def box27686_25_gram273 : Tree 12 := .split 10 0xb193b3989873974090739740978387a3a341a471 1 7 (-128706395954769) box27686_25_gram274 box27686_25_gram275
private theorem box27686_25_gram273_checked : box27686_25_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram273_run box27686_25_gram273_left_eq box27686_25_gram273_right_eq box27686_25_gram274_checked box27686_25_gram275_checked

private def box27686_25_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram272_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram276_run0 : Option (Grid 12) := box27686_25_gram276_run0Rows.map Grid.ofRows
private theorem box27686_25_gram276_run0_eq : (box27686_25_gram272_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram276_run0 := by decide +kernel

private theorem box27686_25_gram276_run : box27686_25_gram272_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram276_run0 :=
  box27686_25_gram276_run0_eq

def box27686_25_gram276 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram276_checked : box27686_25_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram272_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram276_run (by decide +kernel)

def box27686_25_gram272 : Tree 12 := .split 1 0x7031 1 10 (174567631382846) box27686_25_gram273 box27686_25_gram276
private theorem box27686_25_gram272_checked : box27686_25_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram270_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram272_run box27686_25_gram272_left_eq box27686_25_gram272_right_eq box27686_25_gram273_checked box27686_25_gram276_checked

def box27686_25_gram270 : Tree 12 := .split 10 0x9840849384719741981084a7914387a1a4714371 3 7 (-15735491598025) box27686_25_gram271 box27686_25_gram272
private theorem box27686_25_gram270_checked : box27686_25_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram266_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram270_run box27686_25_gram270_left_eq box27686_25_gram270_right_eq box27686_25_gram271_checked box27686_25_gram272_checked

def box27686_25_gram266 : Tree 12 := .split 2 0x87a381a3 1 7 (-139550024769679) box27686_25_gram267 box27686_25_gram270
private theorem box27686_25_gram266_checked : box27686_25_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram265_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram266_run box27686_25_gram266_left_eq box27686_25_gram266_right_eq box27686_25_gram267_checked box27686_25_gram270_checked

private def box27686_25_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram265_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram277_run0 : Option (Grid 12) := box27686_25_gram277_run0Rows.map Grid.ofRows
private theorem box27686_25_gram277_run0_eq : (box27686_25_gram265_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram277_run0 := by decide +kernel

private theorem box27686_25_gram277_run : box27686_25_gram265_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram277_run0 :=
  box27686_25_gram277_run0_eq

def box27686_25_gram277 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram277_checked : box27686_25_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram265_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram277_run (by decide +kernel)

def box27686_25_gram265 : Tree 12 := .split 0 0x0 1 10 (185908604231444) box27686_25_gram266 box27686_25_gram277
private theorem box27686_25_gram265_checked : box27686_25_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram264_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram265_run box27686_25_gram265_left_eq box27686_25_gram265_right_eq box27686_25_gram266_checked box27686_25_gram277_checked

private def box27686_25_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram264_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_25_gram278_run0 : Option (Grid 12) := box27686_25_gram278_run0Rows.map Grid.ofRows
private theorem box27686_25_gram278_run0_eq : (box27686_25_gram264_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_25_gram278_run0 := by decide +kernel

private theorem box27686_25_gram278_run : box27686_25_gram264_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_25_gram278_run0 :=
  box27686_25_gram278_run0_eq

private def box27686_25_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram278_run0 0 0 1 10 (185908604231444) false).map Grid.toRows)
private def box27686_25_gram278_left : Option (Grid 12) := box27686_25_gram278_leftRows.map Grid.ofRows
private theorem box27686_25_gram278_left_eq : splitChild? row27686Orientation.signs box27686_25_gram278_run0 0 0 1 10 (185908604231444) false = box27686_25_gram278_left := by decide +kernel

private def box27686_25_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram278_run0 0 0 1 10 (185908604231444) true).map Grid.toRows)
private def box27686_25_gram278_right : Option (Grid 12) := box27686_25_gram278_rightRows.map Grid.ofRows
private theorem box27686_25_gram278_right_eq : splitChild? row27686Orientation.signs box27686_25_gram278_run0 0 0 1 10 (185908604231444) true = box27686_25_gram278_right := by decide +kernel

private def box27686_25_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram278_left.bind (run row27686Orientation.signs 2 0x87a375a3))).map Grid.toRows)
private def box27686_25_gram279_run0 : Option (Grid 12) := box27686_25_gram279_run0Rows.map Grid.ofRows
private theorem box27686_25_gram279_run0_eq : (box27686_25_gram278_left.bind (run row27686Orientation.signs 2 0x87a375a3)) = box27686_25_gram279_run0 := by decide +kernel

private theorem box27686_25_gram279_run : box27686_25_gram278_left.bind (run row27686Orientation.signs 2 0x87a375a3) = box27686_25_gram279_run0 :=
  box27686_25_gram279_run0_eq

private def box27686_25_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram279_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram279_left : Option (Grid 12) := box27686_25_gram279_leftRows.map Grid.ofRows
private theorem box27686_25_gram279_left_eq : splitChild? row27686Orientation.signs box27686_25_gram279_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram279_left := by decide +kernel

private def box27686_25_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram279_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram279_right : Option (Grid 12) := box27686_25_gram279_rightRows.map Grid.ofRows
private theorem box27686_25_gram279_right_eq : splitChild? row27686Orientation.signs box27686_25_gram279_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram279_right := by decide +kernel

private def box27686_25_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram279_left.bind (run row27686Orientation.signs 8 0xa573a3517351753171a5a17553717531))).map Grid.toRows)
private def box27686_25_gram280_run0 : Option (Grid 12) := box27686_25_gram280_run0Rows.map Grid.ofRows
private theorem box27686_25_gram280_run0_eq : (box27686_25_gram279_left.bind (run row27686Orientation.signs 8 0xa573a3517351753171a5a17553717531)) = box27686_25_gram280_run0 := by decide +kernel

private theorem box27686_25_gram280_run : box27686_25_gram279_left.bind (run row27686Orientation.signs 8 0xa573a3517351753171a5a17553717531) = box27686_25_gram280_run0 :=
  box27686_25_gram280_run0_eq

def box27686_25_gram280 : Tree 12 := .close 8 0xa573a3517351753171a5a17553717531
private theorem box27686_25_gram280_checked : box27686_25_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram279_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram280_run (by decide +kernel)

private def box27686_25_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram279_right.bind (run row27686Orientation.signs 13 0x849398408493847198a381a3a341a94084a787a1a47143719741))).map Grid.toRows)
private def box27686_25_gram281_run0 : Option (Grid 12) := box27686_25_gram281_run0Rows.map Grid.ofRows
private theorem box27686_25_gram281_run0_eq : (box27686_25_gram279_right.bind (run row27686Orientation.signs 13 0x849398408493847198a381a3a341a94084a787a1a47143719741)) = box27686_25_gram281_run0 := by decide +kernel

private theorem box27686_25_gram281_run : box27686_25_gram279_right.bind (run row27686Orientation.signs 13 0x849398408493847198a381a3a341a94084a787a1a47143719741) = box27686_25_gram281_run0 :=
  box27686_25_gram281_run0_eq

private def box27686_25_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram281_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram281_left : Option (Grid 12) := box27686_25_gram281_leftRows.map Grid.ofRows
private theorem box27686_25_gram281_left_eq : splitChild? row27686Orientation.signs box27686_25_gram281_run0 0 0 3 7 (7877775931097) false = box27686_25_gram281_left := by decide +kernel

private def box27686_25_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram281_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram281_right : Option (Grid 12) := box27686_25_gram281_rightRows.map Grid.ofRows
private theorem box27686_25_gram281_right_eq : splitChild? row27686Orientation.signs box27686_25_gram281_run0 0 0 3 7 (7877775931097) true = box27686_25_gram281_right := by decide +kernel

private def box27686_25_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram281_left.bind (run row27686Orientation.signs 10 0x917340319840974080a384934371a03170319840))).map Grid.toRows)
private def box27686_25_gram282_run0 : Option (Grid 12) := box27686_25_gram282_run0Rows.map Grid.ofRows
private theorem box27686_25_gram282_run0_eq : (box27686_25_gram281_left.bind (run row27686Orientation.signs 10 0x917340319840974080a384934371a03170319840)) = box27686_25_gram282_run0 := by decide +kernel

private theorem box27686_25_gram282_run : box27686_25_gram281_left.bind (run row27686Orientation.signs 10 0x917340319840974080a384934371a03170319840) = box27686_25_gram282_run0 :=
  box27686_25_gram282_run0_eq

private def box27686_25_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram282_run0 0 0 1 10 (174567631382846) false).map Grid.toRows)
private def box27686_25_gram282_left : Option (Grid 12) := box27686_25_gram282_leftRows.map Grid.ofRows
private theorem box27686_25_gram282_left_eq : splitChild? row27686Orientation.signs box27686_25_gram282_run0 0 0 1 10 (174567631382846) false = box27686_25_gram282_left := by decide +kernel

private def box27686_25_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram282_run0 0 0 1 10 (174567631382846) true).map Grid.toRows)
private def box27686_25_gram282_right : Option (Grid 12) := box27686_25_gram282_rightRows.map Grid.ofRows
private theorem box27686_25_gram282_right_eq : splitChild? row27686Orientation.signs box27686_25_gram282_run0 0 0 1 10 (174567631382846) true = box27686_25_gram282_right := by decide +kernel

private def box27686_25_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram282_left.bind (run row27686Orientation.signs 8 0xba81b193b783b398987387a381a3a341))).map Grid.toRows)
private def box27686_25_gram283_run0 : Option (Grid 12) := box27686_25_gram283_run0Rows.map Grid.ofRows
private theorem box27686_25_gram283_run0_eq : (box27686_25_gram282_left.bind (run row27686Orientation.signs 8 0xba81b193b783b398987387a381a3a341)) = box27686_25_gram283_run0 := by decide +kernel

private theorem box27686_25_gram283_run : box27686_25_gram282_left.bind (run row27686Orientation.signs 8 0xba81b193b783b398987387a381a3a341) = box27686_25_gram283_run0 :=
  box27686_25_gram283_run0_eq

private def box27686_25_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram283_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram283_left : Option (Grid 12) := box27686_25_gram283_leftRows.map Grid.ofRows
private theorem box27686_25_gram283_left_eq : splitChild? row27686Orientation.signs box27686_25_gram283_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram283_left := by decide +kernel

private def box27686_25_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram283_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram283_right : Option (Grid 12) := box27686_25_gram283_rightRows.map Grid.ofRows
private theorem box27686_25_gram283_right_eq : splitChild? row27686Orientation.signs box27686_25_gram283_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram283_right := by decide +kernel

private def box27686_25_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram283_left.bind (run row27686Orientation.signs 32 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a875a38793ba83a9739873b5739573857385a15371a351974095b8b3a8b39887a375a381a387939873b5738573907385a15371a34140319740b7a887a381a3907375a1a471a371437175317031))).map Grid.toRows)
private def box27686_25_gram284_run0 : Option (Grid 12) := box27686_25_gram284_run0Rows.map Grid.ofRows
private theorem box27686_25_gram284_run0_eq : (box27686_25_gram283_left.bind (run row27686Orientation.signs 32 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a875a38793ba83a9739873b5739573857385a15371a351974095b8b3a8b39887a375a381a387939873b5738573907385a15371a34140319740b7a887a381a3907375a1a471a371437175317031)) = box27686_25_gram284_run0 := by decide +kernel

private def box27686_25_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram284_run0.bind (run row27686Orientation.signs 17 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a875a38793ba83a9739873b573))).map Grid.toRows)
private def box27686_25_gram284_run32 : Option (Grid 12) := box27686_25_gram284_run32Rows.map Grid.ofRows
private theorem box27686_25_gram284_run32_eq : (box27686_25_gram284_run0.bind (run row27686Orientation.signs 17 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a875a38793ba83a9739873b573)) = box27686_25_gram284_run32 := by decide +kernel

private theorem box27686_25_gram284_run : box27686_25_gram283_left.bind (run row27686Orientation.signs 49 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a875a38793ba83a9739873b5739573857385a15371a351974095b8b3a8b39887a375a381a387939873b5738573907385a15371a34140319740b7a887a381a3907375a1a471a371437175317031) = box27686_25_gram284_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a875a38793ba83a9739873b5739573857385a15371a351974095b8b3a8b39887a375a381a387939873b5738573907385a15371a34140319740b7a887a381a3907375a1a471a371437175317031 box27686_25_gram284_run0_eq (box27686_25_gram284_run32_eq)

def box27686_25_gram284 : Tree 12 := .close 49 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a875a38793ba83a9739873b5739573857385a15371a351974095b8b3a8b39887a375a381a387939873b5738573907385a15371a34140319740b7a887a381a3907375a1a471a371437175317031
private theorem box27686_25_gram284_checked : box27686_25_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram283_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram284_run (by decide +kernel)

private def box27686_25_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram283_right.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b1988793b193a973987391739740b3a8a3414031327075a1a47143717031))).map Grid.toRows)
private def box27686_25_gram285_run0 : Option (Grid 12) := box27686_25_gram285_run0Rows.map Grid.ofRows
private theorem box27686_25_gram285_run0_eq : (box27686_25_gram283_right.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b1988793b193a973987391739740b3a8a3414031327075a1a47143717031)) = box27686_25_gram285_run0 := by decide +kernel

private theorem box27686_25_gram285_run : box27686_25_gram283_right.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b1988793b193a973987391739740b3a8a3414031327075a1a47143717031) = box27686_25_gram285_run0 :=
  box27686_25_gram285_run0_eq

def box27686_25_gram285 : Tree 12 := .close 26 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b1988793b193a973987391739740b3a8a3414031327075a1a47143717031
private theorem box27686_25_gram285_checked : box27686_25_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram283_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram285_run (by decide +kernel)

def box27686_25_gram283 : Tree 12 := .split 8 0xba81b193b783b398987387a381a3a341 1 7 (-128706395954769) box27686_25_gram284 box27686_25_gram285
private theorem box27686_25_gram283_checked : box27686_25_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram282_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram283_run box27686_25_gram283_left_eq box27686_25_gram283_right_eq box27686_25_gram284_checked box27686_25_gram285_checked

private def box27686_25_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram282_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram286_run0 : Option (Grid 12) := box27686_25_gram286_run0Rows.map Grid.ofRows
private theorem box27686_25_gram286_run0_eq : (box27686_25_gram282_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram286_run0 := by decide +kernel

private theorem box27686_25_gram286_run : box27686_25_gram282_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram286_run0 :=
  box27686_25_gram286_run0_eq

def box27686_25_gram286 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram286_checked : box27686_25_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram282_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram286_run (by decide +kernel)

def box27686_25_gram282 : Tree 12 := .split 10 0x917340319840974080a384934371a03170319840 1 10 (174567631382846) box27686_25_gram283 box27686_25_gram286
private theorem box27686_25_gram282_checked : box27686_25_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram281_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram282_run box27686_25_gram282_left_eq box27686_25_gram282_right_eq box27686_25_gram283_checked box27686_25_gram286_checked

private def box27686_25_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram281_right.bind (run row27686Orientation.signs 4 0x5073753170319840))).map Grid.toRows)
private def box27686_25_gram287_run0 : Option (Grid 12) := box27686_25_gram287_run0Rows.map Grid.ofRows
private theorem box27686_25_gram287_run0_eq : (box27686_25_gram281_right.bind (run row27686Orientation.signs 4 0x5073753170319840)) = box27686_25_gram287_run0 := by decide +kernel

private theorem box27686_25_gram287_run : box27686_25_gram281_right.bind (run row27686Orientation.signs 4 0x5073753170319840) = box27686_25_gram287_run0 :=
  box27686_25_gram287_run0_eq

private def box27686_25_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram287_run0 0 0 1 10 (174567631382846) false).map Grid.toRows)
private def box27686_25_gram287_left : Option (Grid 12) := box27686_25_gram287_leftRows.map Grid.ofRows
private theorem box27686_25_gram287_left_eq : splitChild? row27686Orientation.signs box27686_25_gram287_run0 0 0 1 10 (174567631382846) false = box27686_25_gram287_left := by decide +kernel

private def box27686_25_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram287_run0 0 0 1 10 (174567631382846) true).map Grid.toRows)
private def box27686_25_gram287_right : Option (Grid 12) := box27686_25_gram287_rightRows.map Grid.ofRows
private theorem box27686_25_gram287_right_eq : splitChild? row27686Orientation.signs box27686_25_gram287_run0 0 0 1 10 (174567631382846) true = box27686_25_gram287_right := by decide +kernel

private def box27686_25_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram287_left.bind (run row27686Orientation.signs 32 0x437575a370a3a27390735371403132a0437575a3a273a35132a09740a2735371a051503132a075a370a3a273a35132a0a273537132a075a3a273a351a0515371327075a354a1a471))).map Grid.toRows)
private def box27686_25_gram288_run0 : Option (Grid 12) := box27686_25_gram288_run0Rows.map Grid.ofRows
private theorem box27686_25_gram288_run0_eq : (box27686_25_gram287_left.bind (run row27686Orientation.signs 32 0x437575a370a3a27390735371403132a0437575a3a273a35132a09740a2735371a051503132a075a370a3a273a35132a0a273537132a075a3a273a351a0515371327075a354a1a471)) = box27686_25_gram288_run0 := by decide +kernel

private def box27686_25_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram288_run0.bind (run row27686Orientation.signs 4 0x437575a370a3a273))).map Grid.toRows)
private def box27686_25_gram288_run32 : Option (Grid 12) := box27686_25_gram288_run32Rows.map Grid.ofRows
private theorem box27686_25_gram288_run32_eq : (box27686_25_gram288_run0.bind (run row27686Orientation.signs 4 0x437575a370a3a273)) = box27686_25_gram288_run32 := by decide +kernel

private theorem box27686_25_gram288_run : box27686_25_gram287_left.bind (run row27686Orientation.signs 36 0x437575a370a3a27390735371403132a0437575a3a273a35132a09740a2735371a051503132a075a370a3a273a35132a0a273537132a075a3a273a351a0515371327075a354a1a471) = box27686_25_gram288_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x437575a370a3a27390735371403132a0437575a3a273a35132a09740a2735371a051503132a075a370a3a273a35132a0a273537132a075a3a273a351a0515371327075a354a1a471 box27686_25_gram288_run0_eq (box27686_25_gram288_run32_eq)

private def box27686_25_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram288_run32 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram288_left : Option (Grid 12) := box27686_25_gram288_leftRows.map Grid.ofRows
private theorem box27686_25_gram288_left_eq : splitChild? row27686Orientation.signs box27686_25_gram288_run32 0 0 1 7 (-128706395954769) false = box27686_25_gram288_left := by decide +kernel

private def box27686_25_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram288_run32 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram288_right : Option (Grid 12) := box27686_25_gram288_rightRows.map Grid.ofRows
private theorem box27686_25_gram288_right_eq : splitChild? row27686Orientation.signs box27686_25_gram288_run32 0 0 1 7 (-128706395954769) true = box27686_25_gram288_right := by decide +kernel

private def box27686_25_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram288_left.bind (run row27686Orientation.signs 4 0xa031a37553717531))).map Grid.toRows)
private def box27686_25_gram289_run0 : Option (Grid 12) := box27686_25_gram289_run0Rows.map Grid.ofRows
private theorem box27686_25_gram289_run0_eq : (box27686_25_gram288_left.bind (run row27686Orientation.signs 4 0xa031a37553717531)) = box27686_25_gram289_run0 := by decide +kernel

private theorem box27686_25_gram289_run : box27686_25_gram288_left.bind (run row27686Orientation.signs 4 0xa031a37553717531) = box27686_25_gram289_run0 :=
  box27686_25_gram289_run0_eq

def box27686_25_gram289 : Tree 12 := .close 4 0xa031a37553717531
private theorem box27686_25_gram289_checked : box27686_25_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram288_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram289_run (by decide +kernel)

private def box27686_25_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram288_right.bind (run row27686Orientation.signs 32 0xa152a251215052b6b265b2a3b573a2735273ba81b7815371503132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a07353718741a341403132a0a940974087a381a38493a273a073907375a1a4714371a3517031403132a09740))).map Grid.toRows)
private def box27686_25_gram290_run0 : Option (Grid 12) := box27686_25_gram290_run0Rows.map Grid.ofRows
private theorem box27686_25_gram290_run0_eq : (box27686_25_gram288_right.bind (run row27686Orientation.signs 32 0xa152a251215052b6b265b2a3b573a2735273ba81b7815371503132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a07353718741a341403132a0a940974087a381a38493a273a073907375a1a4714371a3517031403132a09740)) = box27686_25_gram290_run0 := by decide +kernel

private def box27686_25_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram290_run0.bind (run row27686Orientation.signs 26 0xa152a251215052b6b265b2a3b573a2735273ba81b7815371503132a0b7a8b398b19875a38793b193ba839873a2739173537132a0))).map Grid.toRows)
private def box27686_25_gram290_run32 : Option (Grid 12) := box27686_25_gram290_run32Rows.map Grid.ofRows
private theorem box27686_25_gram290_run32_eq : (box27686_25_gram290_run0.bind (run row27686Orientation.signs 26 0xa152a251215052b6b265b2a3b573a2735273ba81b7815371503132a0b7a8b398b19875a38793b193ba839873a2739173537132a0)) = box27686_25_gram290_run32 := by decide +kernel

private theorem box27686_25_gram290_run : box27686_25_gram288_right.bind (run row27686Orientation.signs 58 0xa152a251215052b6b265b2a3b573a2735273ba81b7815371503132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a07353718741a341403132a0a940974087a381a38493a273a073907375a1a4714371a3517031403132a09740) = box27686_25_gram290_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa152a251215052b6b265b2a3b573a2735273ba81b7815371503132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a07353718741a341403132a0a940974087a381a38493a273a073907375a1a4714371a3517031403132a09740 box27686_25_gram290_run0_eq (box27686_25_gram290_run32_eq)

def box27686_25_gram290 : Tree 12 := .close 58 0xa152a251215052b6b265b2a3b573a2735273ba81b7815371503132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a07353718741a341403132a0a940974087a381a38493a273a073907375a1a4714371a3517031403132a09740
private theorem box27686_25_gram290_checked : box27686_25_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram288_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram290_run (by decide +kernel)

def box27686_25_gram288 : Tree 12 := .split 36 0x437575a370a3a27390735371403132a0437575a3a273a35132a09740a2735371a051503132a075a370a3a273a35132a0a273537132a075a3a273a351a0515371327075a354a1a471 1 7 (-128706395954769) box27686_25_gram289 box27686_25_gram290
private theorem box27686_25_gram288_checked : box27686_25_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram287_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram288_run box27686_25_gram288_left_eq box27686_25_gram288_right_eq box27686_25_gram289_checked box27686_25_gram290_checked

private def box27686_25_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram287_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram291_run0 : Option (Grid 12) := box27686_25_gram291_run0Rows.map Grid.ofRows
private theorem box27686_25_gram291_run0_eq : (box27686_25_gram287_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram291_run0 := by decide +kernel

private theorem box27686_25_gram291_run : box27686_25_gram287_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram291_run0 :=
  box27686_25_gram291_run0_eq

def box27686_25_gram291 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram291_checked : box27686_25_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram287_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram291_run (by decide +kernel)

def box27686_25_gram287 : Tree 12 := .split 4 0x5073753170319840 1 10 (174567631382846) box27686_25_gram288 box27686_25_gram291
private theorem box27686_25_gram287_checked : box27686_25_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram287_run box27686_25_gram287_left_eq box27686_25_gram287_right_eq box27686_25_gram288_checked box27686_25_gram291_checked

def box27686_25_gram281 : Tree 12 := .split 13 0x849398408493847198a381a3a341a94084a787a1a47143719741 3 7 (7877775931097) box27686_25_gram282 box27686_25_gram287
private theorem box27686_25_gram281_checked : box27686_25_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram279_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram281_run box27686_25_gram281_left_eq box27686_25_gram281_right_eq box27686_25_gram282_checked box27686_25_gram287_checked

def box27686_25_gram279 : Tree 12 := .split 2 0x87a375a3 1 7 (-139550024769679) box27686_25_gram280 box27686_25_gram281
private theorem box27686_25_gram279_checked : box27686_25_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram278_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram279_run box27686_25_gram279_left_eq box27686_25_gram279_right_eq box27686_25_gram280_checked box27686_25_gram281_checked

private def box27686_25_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram278_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram292_run0 : Option (Grid 12) := box27686_25_gram292_run0Rows.map Grid.ofRows
private theorem box27686_25_gram292_run0_eq : (box27686_25_gram278_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram292_run0 := by decide +kernel

private theorem box27686_25_gram292_run : box27686_25_gram278_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram292_run0 :=
  box27686_25_gram292_run0_eq

def box27686_25_gram292 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram292_checked : box27686_25_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram278_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram292_run (by decide +kernel)

def box27686_25_gram278 : Tree 12 := .split 1 0x9173 1 10 (185908604231444) box27686_25_gram279 box27686_25_gram292
private theorem box27686_25_gram278_checked : box27686_25_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram264_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram278_run box27686_25_gram278_left_eq box27686_25_gram278_right_eq box27686_25_gram279_checked box27686_25_gram292_checked

def box27686_25_gram264 : Tree 12 := .split 2 0x43755471 3 7 (-3928857833464) box27686_25_gram265 box27686_25_gram278
private theorem box27686_25_gram264_checked : box27686_25_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram262_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram264_run box27686_25_gram264_left_eq box27686_25_gram264_right_eq box27686_25_gram265_checked box27686_25_gram278_checked

def box27686_25_gram262 : Tree 12 := .split 5 0x80a3a03175a3a351a931 1 7 (-161237282399499) box27686_25_gram263 box27686_25_gram264
theorem box27686_25_gram262_checked : box27686_25_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram262_run box27686_25_gram262_left_eq box27686_25_gram262_right_eq box27686_25_gram263_checked box27686_25_gram264_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
