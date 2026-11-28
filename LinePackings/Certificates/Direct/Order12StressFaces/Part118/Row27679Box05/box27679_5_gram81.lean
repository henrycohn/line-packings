module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_5_gram81_run : box27679_5_gram80_left.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram80_left :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram80_left

private def box27679_5_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram80_left 0 0 3 4 (145441184225994) false).map Grid.toRows)
private def box27679_5_gram81_left : Option (Grid 12) := box27679_5_gram81_leftRows.map Grid.ofRows
private theorem box27679_5_gram81_left_eq : splitChild? row27679Orientation.signs box27679_5_gram80_left 0 0 3 4 (145441184225994) false = box27679_5_gram81_left := by decide +kernel

private def box27679_5_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram80_left 0 0 3 4 (145441184225994) true).map Grid.toRows)
private def box27679_5_gram81_right : Option (Grid 12) := box27679_5_gram81_rightRows.map Grid.ofRows
private theorem box27679_5_gram81_right_eq : splitChild? row27679Orientation.signs box27679_5_gram80_left 0 0 3 4 (145441184225994) true = box27679_5_gram81_right := by decide +kernel

private def box27679_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram81_left.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27679_5_gram82_run0 : Option (Grid 12) := box27679_5_gram82_run0Rows.map Grid.ofRows
private theorem box27679_5_gram82_run0_eq : (box27679_5_gram81_left.bind (run row27679Orientation.signs 1 0x5431)) = box27679_5_gram82_run0 := by decide +kernel

private theorem box27679_5_gram82_run : box27679_5_gram81_left.bind (run row27679Orientation.signs 1 0x5431) = box27679_5_gram82_run0 :=
  box27679_5_gram82_run0_eq

private def box27679_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram82_run0 0 0 1 7 (-90470197523757) false).map Grid.toRows)
private def box27679_5_gram82_left : Option (Grid 12) := box27679_5_gram82_leftRows.map Grid.ofRows
private theorem box27679_5_gram82_left_eq : splitChild? row27679Orientation.signs box27679_5_gram82_run0 0 0 1 7 (-90470197523757) false = box27679_5_gram82_left := by decide +kernel

private def box27679_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram82_run0 0 0 1 7 (-90470197523757) true).map Grid.toRows)
private def box27679_5_gram82_right : Option (Grid 12) := box27679_5_gram82_rightRows.map Grid.ofRows
private theorem box27679_5_gram82_right_eq : splitChild? row27679Orientation.signs box27679_5_gram82_run0 0 0 1 7 (-90470197523757) true = box27679_5_gram82_right := by decide +kernel

private def box27679_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram82_left.bind (run row27679Orientation.signs 3 0x703175417341))).map Grid.toRows)
private def box27679_5_gram83_run0 : Option (Grid 12) := box27679_5_gram83_run0Rows.map Grid.ofRows
private theorem box27679_5_gram83_run0_eq : (box27679_5_gram82_left.bind (run row27679Orientation.signs 3 0x703175417341)) = box27679_5_gram83_run0 := by decide +kernel

private theorem box27679_5_gram83_run : box27679_5_gram82_left.bind (run row27679Orientation.signs 3 0x703175417341) = box27679_5_gram83_run0 :=
  box27679_5_gram83_run0_eq

private def box27679_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram83_run0 0 0 3 4 (135347298500308) false).map Grid.toRows)
private def box27679_5_gram83_left : Option (Grid 12) := box27679_5_gram83_leftRows.map Grid.ofRows
private theorem box27679_5_gram83_left_eq : splitChild? row27679Orientation.signs box27679_5_gram83_run0 0 0 3 4 (135347298500308) false = box27679_5_gram83_left := by decide +kernel

private def box27679_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram83_run0 0 0 3 4 (135347298500308) true).map Grid.toRows)
private def box27679_5_gram83_right : Option (Grid 12) := box27679_5_gram83_rightRows.map Grid.ofRows
private theorem box27679_5_gram83_right_eq : splitChild? row27679Orientation.signs box27679_5_gram83_run0 0 0 3 4 (135347298500308) true = box27679_5_gram83_right := by decide +kernel

private def box27679_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram83_left.bind (run row27679Orientation.signs 32 0xa75475a354a3a471a451a341a387a187a17575a3a85185baa1b8a8b7a387b584b184819398438543b7818471854185a7a897a397819398739843547197419840b193b7838073756391437541734154314031))).map Grid.toRows)
private def box27679_5_gram84_run0 : Option (Grid 12) := box27679_5_gram84_run0Rows.map Grid.ofRows
private theorem box27679_5_gram84_run0_eq : (box27679_5_gram83_left.bind (run row27679Orientation.signs 32 0xa75475a354a3a471a451a341a387a187a17575a3a85185baa1b8a8b7a387b584b184819398438543b7818471854185a7a897a397819398739843547197419840b193b7838073756391437541734154314031)) = box27679_5_gram84_run0 := by decide +kernel

private def box27679_5_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram84_run0.bind (run row27679Orientation.signs 9 0xa75475a354a3a471a451a341a387a187a175))).map Grid.toRows)
private def box27679_5_gram84_run32 : Option (Grid 12) := box27679_5_gram84_run32Rows.map Grid.ofRows
private theorem box27679_5_gram84_run32_eq : (box27679_5_gram84_run0.bind (run row27679Orientation.signs 9 0xa75475a354a3a471a451a341a387a187a175)) = box27679_5_gram84_run32 := by decide +kernel

private theorem box27679_5_gram84_run : box27679_5_gram83_left.bind (run row27679Orientation.signs 41 0xa75475a354a3a471a451a341a387a187a17575a3a85185baa1b8a8b7a387b584b184819398438543b7818471854185a7a897a397819398739843547197419840b193b7838073756391437541734154314031) = box27679_5_gram84_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa75475a354a3a471a451a341a387a187a17575a3a85185baa1b8a8b7a387b584b184819398438543b7818471854185a7a897a397819398739843547197419840b193b7838073756391437541734154314031 box27679_5_gram84_run0_eq (box27679_5_gram84_run32_eq)

def box27679_5_gram84 : Tree 12 := .close 41 0xa75475a354a3a471a451a341a387a187a17575a3a85185baa1b8a8b7a387b584b184819398438543b7818471854185a7a897a397819398739843547197419840b193b7838073756391437541734154314031
private theorem box27679_5_gram84_checked : box27679_5_gram84.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram83_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram84_run (by decide +kernel)

private def box27679_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram83_right.bind (run row27679Orientation.signs 32 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a4715471a371a0517051a3415341a17575a3a65354715031a387a187a35475a3a453a871a8515341a49085a7a387a187a087b584a854a3548573a4538571a4715471a05185a7a187a17475a3a453a387b084a473a897a3878193987350419840a897a397847154719271974198409740817380737563914390438043734170414031))).map Grid.toRows)
private def box27679_5_gram85_run0 : Option (Grid 12) := box27679_5_gram85_run0Rows.map Grid.ofRows
private theorem box27679_5_gram85_run0_eq : (box27679_5_gram83_right.bind (run row27679Orientation.signs 32 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a4715471a371a0517051a3415341a17575a3a65354715031a387a187a35475a3a453a871a8515341a49085a7a387a187a087b584a854a3548573a4538571a4715471a05185a7a187a17475a3a453a387b084a473a897a3878193987350419840a897a397847154719271974198409740817380737563914390438043734170414031)) = box27679_5_gram85_run0 := by decide +kernel

private def box27679_5_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram85_run0.bind (run row27679Orientation.signs 32 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a4715471a371a0517051a3415341a17575a3a65354715031a387a187a35475a3a453a871a8515341a49085a7a387a187a087b584a854a3548573a4538571a4715471))).map Grid.toRows)
private def box27679_5_gram85_run32 : Option (Grid 12) := box27679_5_gram85_run32Rows.map Grid.ofRows
private theorem box27679_5_gram85_run32_eq : (box27679_5_gram85_run0.bind (run row27679Orientation.signs 32 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a4715471a371a0517051a3415341a17575a3a65354715031a387a187a35475a3a453a871a8515341a49085a7a387a187a087b584a854a3548573a4538571a4715471)) = box27679_5_gram85_run32 := by decide +kernel

private def box27679_5_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram85_run32.bind (run row27679Orientation.signs 32 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a471))).map Grid.toRows)
private def box27679_5_gram85_run64 : Option (Grid 12) := box27679_5_gram85_run64Rows.map Grid.ofRows
private theorem box27679_5_gram85_run64_eq : (box27679_5_gram85_run32.bind (run row27679Orientation.signs 32 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a471)) = box27679_5_gram85_run64 := by decide +kernel

private def box27679_5_gram85_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram85_run64.bind (run row27679Orientation.signs 4 0x97609720762060a9))).map Grid.toRows)
private def box27679_5_gram85_run96 : Option (Grid 12) := box27679_5_gram85_run96Rows.map Grid.ofRows
private theorem box27679_5_gram85_run96_eq : (box27679_5_gram85_run64.bind (run row27679Orientation.signs 4 0x97609720762060a9)) = box27679_5_gram85_run96 := by decide +kernel

private theorem box27679_5_gram85_run : box27679_5_gram83_right.bind (run row27679Orientation.signs 100 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a4715471a371a0517051a3415341a17575a3a65354715031a387a187a35475a3a453a871a8515341a49085a7a387a187a087b584a854a3548573a4538571a4715471a05185a7a187a17475a3a453a387b084a473a897a3878193987350419840a897a397847154719271974198409740817380737563914390438043734170414031) = box27679_5_gram85_run96 :=
  run_from_eq row27679Orientation.signs 32 68 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a4715471a371a0517051a3415341a17575a3a65354715031a387a187a35475a3a453a871a8515341a49085a7a387a187a087b584a854a3548573a4538571a4715471a05185a7a187a17475a3a453a387b084a473a897a3878193987350419840a897a397847154719271974198409740817380737563914390438043734170414031 box27679_5_gram85_run0_eq (run_from_eq row27679Orientation.signs 32 36 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a4715471a371a0517051a3415341a17575a3a65354715031a387a187a35475a3a453a871a8515341a49085a7a387a187a087b584a854a3548573a4538571a4715471 box27679_5_gram85_run32_eq (run_from_eq row27679Orientation.signs 32 4 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a471 box27679_5_gram85_run64_eq (box27679_5_gram85_run96_eq)))

def box27679_5_gram85 : Tree 12 := .close 100 0x97609720762060a992a6705476a375a3a673a273a073a65360727632a97154715371a0517051a341a9b03270a387a08773a5a475a175b084a174a354b05476a375a37653a453a4715471a371a0517051a3415341a17575a3a65354715031a387a187a35475a3a453a871a8515341a49085a7a387a187a087b584a854a3548573a4538571a4715471a05185a7a187a17475a3a453a387b084a473a897a3878193987350419840a897a397847154719271974198409740817380737563914390438043734170414031
private theorem box27679_5_gram85_checked : box27679_5_gram85.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram83_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram85_run (by decide +kernel)

def box27679_5_gram83 : Tree 12 := .split 3 0x703175417341 3 4 (135347298500308) box27679_5_gram84 box27679_5_gram85
private theorem box27679_5_gram83_checked : box27679_5_gram83.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram82_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram83_run box27679_5_gram83_left_eq box27679_5_gram83_right_eq box27679_5_gram84_checked box27679_5_gram85_checked

private def box27679_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram82_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_5_gram86_run0 : Option (Grid 12) := box27679_5_gram86_run0Rows.map Grid.ofRows
private theorem box27679_5_gram86_run0_eq : (box27679_5_gram82_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_5_gram86_run0 := by decide +kernel

private theorem box27679_5_gram86_run : box27679_5_gram82_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_5_gram86_run0 :=
  box27679_5_gram86_run0_eq

private def box27679_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram86_run0 0 0 3 4 (135347298500308) false).map Grid.toRows)
private def box27679_5_gram86_left : Option (Grid 12) := box27679_5_gram86_leftRows.map Grid.ofRows
private theorem box27679_5_gram86_left_eq : splitChild? row27679Orientation.signs box27679_5_gram86_run0 0 0 3 4 (135347298500308) false = box27679_5_gram86_left := by decide +kernel

private def box27679_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram86_run0 0 0 3 4 (135347298500308) true).map Grid.toRows)
private def box27679_5_gram86_right : Option (Grid 12) := box27679_5_gram86_rightRows.map Grid.ofRows
private theorem box27679_5_gram86_right_eq : splitChild? row27679Orientation.signs box27679_5_gram86_run0 0 0 3 4 (135347298500308) true = box27679_5_gram86_right := by decide +kernel

private def box27679_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram86_left.bind (run row27679Orientation.signs 32 0x53a7a38773a57385a35475838573a471547185a7a387a187a1757583534185baa871b57185715471a187a175b18475a3a8b7a387b781a897a3978193987397419840b193b78380737563914390437541734154314031))).map Grid.toRows)
private def box27679_5_gram87_run0 : Option (Grid 12) := box27679_5_gram87_run0Rows.map Grid.ofRows
private theorem box27679_5_gram87_run0_eq : (box27679_5_gram86_left.bind (run row27679Orientation.signs 32 0x53a7a38773a57385a35475838573a471547185a7a387a187a1757583534185baa871b57185715471a187a175b18475a3a8b7a387b781a897a3978193987397419840b193b78380737563914390437541734154314031)) = box27679_5_gram87_run0 := by decide +kernel

private def box27679_5_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram87_run0.bind (run row27679Orientation.signs 11 0x53a7a38773a57385a35475838573a471547185a7a387))).map Grid.toRows)
private def box27679_5_gram87_run32 : Option (Grid 12) := box27679_5_gram87_run32Rows.map Grid.ofRows
private theorem box27679_5_gram87_run32_eq : (box27679_5_gram87_run0.bind (run row27679Orientation.signs 11 0x53a7a38773a57385a35475838573a471547185a7a387)) = box27679_5_gram87_run32 := by decide +kernel

private theorem box27679_5_gram87_run : box27679_5_gram86_left.bind (run row27679Orientation.signs 43 0x53a7a38773a57385a35475838573a471547185a7a387a187a1757583534185baa871b57185715471a187a175b18475a3a8b7a387b781a897a3978193987397419840b193b78380737563914390437541734154314031) = box27679_5_gram87_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x53a7a38773a57385a35475838573a471547185a7a387a187a1757583534185baa871b57185715471a187a175b18475a3a8b7a387b781a897a3978193987397419840b193b78380737563914390437541734154314031 box27679_5_gram87_run0_eq (box27679_5_gram87_run32_eq)

def box27679_5_gram87 : Tree 12 := .close 43 0x53a7a38773a57385a35475838573a471547185a7a387a187a1757583534185baa871b57185715471a187a175b18475a3a8b7a387b781a897a3978193987397419840b193b78380737563914390437541734154314031
private theorem box27679_5_gram87_checked : box27679_5_gram87.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram86_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram87_run (by decide +kernel)

private def box27679_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram86_right.bind (run row27679Orientation.signs 32 0x85baa387a840b58475a3a4535471a051a490a387a187a08775a3a051a840a387a187a490a8408573a0515341a187a174a45350438571547175a3a490a387a087a897987392709840a3978471974181738073756376539843914390438043a071734170414031))).map Grid.toRows)
private def box27679_5_gram88_run0 : Option (Grid 12) := box27679_5_gram88_run0Rows.map Grid.ofRows
private theorem box27679_5_gram88_run0_eq : (box27679_5_gram86_right.bind (run row27679Orientation.signs 32 0x85baa387a840b58475a3a4535471a051a490a387a187a08775a3a051a840a387a187a490a8408573a0515341a187a174a45350438571547175a3a490a387a087a897987392709840a3978471974181738073756376539843914390438043a071734170414031)) = box27679_5_gram88_run0 := by decide +kernel

private def box27679_5_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram88_run0.bind (run row27679Orientation.signs 19 0x85baa387a840b58475a3a4535471a051a490a387a187a08775a3a051a840a387a187a490a840))).map Grid.toRows)
private def box27679_5_gram88_run32 : Option (Grid 12) := box27679_5_gram88_run32Rows.map Grid.ofRows
private theorem box27679_5_gram88_run32_eq : (box27679_5_gram88_run0.bind (run row27679Orientation.signs 19 0x85baa387a840b58475a3a4535471a051a490a387a187a08775a3a051a840a387a187a490a840)) = box27679_5_gram88_run32 := by decide +kernel

private theorem box27679_5_gram88_run : box27679_5_gram86_right.bind (run row27679Orientation.signs 51 0x85baa387a840b58475a3a4535471a051a490a387a187a08775a3a051a840a387a187a490a8408573a0515341a187a174a45350438571547175a3a490a387a087a897987392709840a3978471974181738073756376539843914390438043a071734170414031) = box27679_5_gram88_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x85baa387a840b58475a3a4535471a051a490a387a187a08775a3a051a840a387a187a490a8408573a0515341a187a174a45350438571547175a3a490a387a087a897987392709840a3978471974181738073756376539843914390438043a071734170414031 box27679_5_gram88_run0_eq (box27679_5_gram88_run32_eq)

private def box27679_5_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram88_run32 0 0 1 7 (-85364008717609) false).map Grid.toRows)
private def box27679_5_gram88_left : Option (Grid 12) := box27679_5_gram88_leftRows.map Grid.ofRows
private theorem box27679_5_gram88_left_eq : splitChild? row27679Orientation.signs box27679_5_gram88_run32 0 0 1 7 (-85364008717609) false = box27679_5_gram88_left := by decide +kernel

private def box27679_5_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram88_run32 0 0 1 7 (-85364008717609) true).map Grid.toRows)
private def box27679_5_gram88_right : Option (Grid 12) := box27679_5_gram88_rightRows.map Grid.ofRows
private theorem box27679_5_gram88_right_eq : splitChild? row27679Orientation.signs box27679_5_gram88_run32 0 0 1 7 (-85364008717609) true = box27679_5_gram88_right := by decide +kernel

private def box27679_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram88_left.bind (run row27679Orientation.signs 32 0x97527532758152819571927182718251325121909270972085a753a7219792a6759652969576a376a365926576a375a352a3a673a65376329571a3715341703192703270a940a387a187a0875296a895a17575a3a9739873857381738073a4539571547197417541734153417041))).map Grid.toRows)
private def box27679_5_gram89_run0 : Option (Grid 12) := box27679_5_gram89_run0Rows.map Grid.ofRows
private theorem box27679_5_gram89_run0_eq : (box27679_5_gram88_left.bind (run row27679Orientation.signs 32 0x97527532758152819571927182718251325121909270972085a753a7219792a6759652969576a376a365926576a375a352a3a673a65376329571a3715341703192703270a940a387a187a0875296a895a17575a3a9739873857381738073a4539571547197417541734153417041)) = box27679_5_gram89_run0 := by decide +kernel

private def box27679_5_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram89_run0.bind (run row27679Orientation.signs 23 0x97527532758152819571927182718251325121909270972085a753a7219792a6759652969576a376a365926576a3))).map Grid.toRows)
private def box27679_5_gram89_run32 : Option (Grid 12) := box27679_5_gram89_run32Rows.map Grid.ofRows
private theorem box27679_5_gram89_run32_eq : (box27679_5_gram89_run0.bind (run row27679Orientation.signs 23 0x97527532758152819571927182718251325121909270972085a753a7219792a6759652969576a376a365926576a3)) = box27679_5_gram89_run32 := by decide +kernel

private theorem box27679_5_gram89_run : box27679_5_gram88_left.bind (run row27679Orientation.signs 55 0x97527532758152819571927182718251325121909270972085a753a7219792a6759652969576a376a365926576a375a352a3a673a65376329571a3715341703192703270a940a387a187a0875296a895a17575a3a9739873857381738073a4539571547197417541734153417041) = box27679_5_gram89_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0x97527532758152819571927182718251325121909270972085a753a7219792a6759652969576a376a365926576a375a352a3a673a65376329571a3715341703192703270a940a387a187a0875296a895a17575a3a9739873857381738073a4539571547197417541734153417041 box27679_5_gram89_run0_eq (box27679_5_gram89_run32_eq)

def box27679_5_gram89 : Tree 12 := .close 55 0x97527532758152819571927182718251325121909270972085a753a7219792a6759652969576a376a365926576a375a352a3a673a65376329571a3715341703192703270a940a387a187a0875296a895a17575a3a9739873857381738073a4539571547197417541734153417041
private theorem box27679_5_gram89_checked : box27679_5_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram88_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram89_run (by decide +kernel)

private def box27679_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram88_right.bind (run row27679Orientation.signs 20 0x53a77596a376a36575a3a673a6537632a3713270a397a387a187a895a97385739571974173417041))).map Grid.toRows)
private def box27679_5_gram90_run0 : Option (Grid 12) := box27679_5_gram90_run0Rows.map Grid.ofRows
private theorem box27679_5_gram90_run0_eq : (box27679_5_gram88_right.bind (run row27679Orientation.signs 20 0x53a77596a376a36575a3a673a6537632a3713270a397a387a187a895a97385739571974173417041)) = box27679_5_gram90_run0 := by decide +kernel

private theorem box27679_5_gram90_run : box27679_5_gram88_right.bind (run row27679Orientation.signs 20 0x53a77596a376a36575a3a673a6537632a3713270a397a387a187a895a97385739571974173417041) = box27679_5_gram90_run0 :=
  box27679_5_gram90_run0_eq

def box27679_5_gram90 : Tree 12 := .close 20 0x53a77596a376a36575a3a673a6537632a3713270a397a387a187a895a97385739571974173417041
private theorem box27679_5_gram90_checked : box27679_5_gram90.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram88_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram90_run (by decide +kernel)

def box27679_5_gram88 : Tree 12 := .split 51 0x85baa387a840b58475a3a4535471a051a490a387a187a08775a3a051a840a387a187a490a8408573a0515341a187a174a45350438571547175a3a490a387a087a897987392709840a3978471974181738073756376539843914390438043a071734170414031 1 7 (-85364008717609) box27679_5_gram89 box27679_5_gram90
private theorem box27679_5_gram88_checked : box27679_5_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram86_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram88_run box27679_5_gram88_left_eq box27679_5_gram88_right_eq box27679_5_gram89_checked box27679_5_gram90_checked

def box27679_5_gram86 : Tree 12 := .split 2 0x70317341 3 4 (135347298500308) box27679_5_gram87 box27679_5_gram88
private theorem box27679_5_gram86_checked : box27679_5_gram86.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram82_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram86_run box27679_5_gram86_left_eq box27679_5_gram86_right_eq box27679_5_gram87_checked box27679_5_gram88_checked

def box27679_5_gram82 : Tree 12 := .split 1 0x5431 1 7 (-90470197523757) box27679_5_gram83 box27679_5_gram86
private theorem box27679_5_gram82_checked : box27679_5_gram82.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram81_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram82_run box27679_5_gram82_left_eq box27679_5_gram82_right_eq box27679_5_gram83_checked box27679_5_gram86_checked

private def box27679_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram81_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_5_gram91_run0 : Option (Grid 12) := box27679_5_gram91_run0Rows.map Grid.ofRows
private theorem box27679_5_gram91_run0_eq : (box27679_5_gram81_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_5_gram91_run0 := by decide +kernel

private theorem box27679_5_gram91_run : box27679_5_gram81_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_5_gram91_run0 :=
  box27679_5_gram91_run0_eq

private def box27679_5_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram91_run0 0 0 1 7 (-90470197523757) false).map Grid.toRows)
private def box27679_5_gram91_left : Option (Grid 12) := box27679_5_gram91_leftRows.map Grid.ofRows
private theorem box27679_5_gram91_left_eq : splitChild? row27679Orientation.signs box27679_5_gram91_run0 0 0 1 7 (-90470197523757) false = box27679_5_gram91_left := by decide +kernel

private def box27679_5_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram91_run0 0 0 1 7 (-90470197523757) true).map Grid.toRows)
private def box27679_5_gram91_right : Option (Grid 12) := box27679_5_gram91_rightRows.map Grid.ofRows
private theorem box27679_5_gram91_right_eq : splitChild? row27679Orientation.signs box27679_5_gram91_run0 0 0 1 7 (-90470197523757) true = box27679_5_gram91_right := by decide +kernel

private def box27679_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram91_left.bind (run row27679Orientation.signs 2 0x76537031))).map Grid.toRows)
private def box27679_5_gram92_run0 : Option (Grid 12) := box27679_5_gram92_run0Rows.map Grid.ofRows
private theorem box27679_5_gram92_run0_eq : (box27679_5_gram91_left.bind (run row27679Orientation.signs 2 0x76537031)) = box27679_5_gram92_run0 := by decide +kernel

private theorem box27679_5_gram92_run : box27679_5_gram91_left.bind (run row27679Orientation.signs 2 0x76537031) = box27679_5_gram92_run0 :=
  box27679_5_gram92_run0_eq

private def box27679_5_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram92_run0 0 0 3 4 (155535069951680) false).map Grid.toRows)
private def box27679_5_gram92_left : Option (Grid 12) := box27679_5_gram92_leftRows.map Grid.ofRows
private theorem box27679_5_gram92_left_eq : splitChild? row27679Orientation.signs box27679_5_gram92_run0 0 0 3 4 (155535069951680) false = box27679_5_gram92_left := by decide +kernel

private def box27679_5_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram92_run0 0 0 3 4 (155535069951680) true).map Grid.toRows)
private def box27679_5_gram92_right : Option (Grid 12) := box27679_5_gram92_rightRows.map Grid.ofRows
private theorem box27679_5_gram92_right_eq : splitChild? row27679Orientation.signs box27679_5_gram92_run0 0 0 3 4 (155535069951680) true = box27679_5_gram92_right := by decide +kernel

private def box27679_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram92_left.bind (run row27679Orientation.signs 21 0xb490a387b084a897a397987184719741327097409140b083817380739843914390438043734170414031))).map Grid.toRows)
private def box27679_5_gram93_run0 : Option (Grid 12) := box27679_5_gram93_run0Rows.map Grid.ofRows
private theorem box27679_5_gram93_run0_eq : (box27679_5_gram92_left.bind (run row27679Orientation.signs 21 0xb490a387b084a897a397987184719741327097409140b083817380739843914390438043734170414031)) = box27679_5_gram93_run0 := by decide +kernel

private theorem box27679_5_gram93_run : box27679_5_gram92_left.bind (run row27679Orientation.signs 21 0xb490a387b084a897a397987184719741327097409140b083817380739843914390438043734170414031) = box27679_5_gram93_run0 :=
  box27679_5_gram93_run0_eq

private def box27679_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram93_run0 0 0 1 7 (-95576386329905) false).map Grid.toRows)
private def box27679_5_gram93_left : Option (Grid 12) := box27679_5_gram93_leftRows.map Grid.ofRows
private theorem box27679_5_gram93_left_eq : splitChild? row27679Orientation.signs box27679_5_gram93_run0 0 0 1 7 (-95576386329905) false = box27679_5_gram93_left := by decide +kernel

private def box27679_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram93_run0 0 0 1 7 (-95576386329905) true).map Grid.toRows)
private def box27679_5_gram93_right : Option (Grid 12) := box27679_5_gram93_rightRows.map Grid.ofRows
private theorem box27679_5_gram93_right_eq : splitChild? row27679Orientation.signs box27679_5_gram93_run0 0 0 1 7 (-95576386329905) true = box27679_5_gram93_right := by decide +kernel

private def box27679_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram93_left.bind (run row27679Orientation.signs 32 0xa26552a3a673a273a65353a2a352a371a341a490a387a187a0875296a895a17585b4b58475a3987352737563a4537632a13298719571857184715471a9b0b490927032709740a097a387a087b08475a3a973817321738073756376328471974173417041))).map Grid.toRows)
private def box27679_5_gram94_run0 : Option (Grid 12) := box27679_5_gram94_run0Rows.map Grid.ofRows
private theorem box27679_5_gram94_run0_eq : (box27679_5_gram93_left.bind (run row27679Orientation.signs 32 0xa26552a3a673a273a65353a2a352a371a341a490a387a187a0875296a895a17585b4b58475a3987352737563a4537632a13298719571857184715471a9b0b490927032709740a097a387a087b08475a3a973817321738073756376328471974173417041)) = box27679_5_gram94_run0 := by decide +kernel

private def box27679_5_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram94_run0.bind (run row27679Orientation.signs 18 0xa26552a3a673a273a65353a2a352a371a341a490a387a187a0875296a895a17585b4b584))).map Grid.toRows)
private def box27679_5_gram94_run32 : Option (Grid 12) := box27679_5_gram94_run32Rows.map Grid.ofRows
private theorem box27679_5_gram94_run32_eq : (box27679_5_gram94_run0.bind (run row27679Orientation.signs 18 0xa26552a3a673a273a65353a2a352a371a341a490a387a187a0875296a895a17585b4b584)) = box27679_5_gram94_run32 := by decide +kernel

private theorem box27679_5_gram94_run : box27679_5_gram93_left.bind (run row27679Orientation.signs 50 0xa26552a3a673a273a65353a2a352a371a341a490a387a187a0875296a895a17585b4b58475a3987352737563a4537632a13298719571857184715471a9b0b490927032709740a097a387a087b08475a3a973817321738073756376328471974173417041) = box27679_5_gram94_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0xa26552a3a673a273a65353a2a352a371a341a490a387a187a0875296a895a17585b4b58475a3987352737563a4537632a13298719571857184715471a9b0b490927032709740a097a387a087b08475a3a973817321738073756376328471974173417041 box27679_5_gram94_run0_eq (box27679_5_gram94_run32_eq)

def box27679_5_gram94 : Tree 12 := .close 50 0xa26552a3a673a273a65353a2a352a371a341a490a387a187a0875296a895a17585b4b58475a3987352737563a4537632a13298719571857184715471a9b0b490927032709740a097a387a087b08475a3a973817321738073756376328471974173417041
private theorem box27679_5_gram94_checked : box27679_5_gram94.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram93_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram94_run (by decide +kernel)

private def box27679_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram93_right.bind (run row27679Orientation.signs 32 0x716575a3a352a3716197a387a1875296a895a17575a3987375637632987195718571a9b092703270974085a7a897a397a097a387a087b08475a3a973817380737563763298718471974173417041))).map Grid.toRows)
private def box27679_5_gram95_run0 : Option (Grid 12) := box27679_5_gram95_run0Rows.map Grid.ofRows
private theorem box27679_5_gram95_run0_eq : (box27679_5_gram93_right.bind (run row27679Orientation.signs 32 0x716575a3a352a3716197a387a1875296a895a17575a3987375637632987195718571a9b092703270974085a7a897a397a097a387a087b08475a3a973817380737563763298718471974173417041)) = box27679_5_gram95_run0 := by decide +kernel

private def box27679_5_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram95_run0.bind (run row27679Orientation.signs 7 0x716575a3a352a3716197a387a187))).map Grid.toRows)
private def box27679_5_gram95_run32 : Option (Grid 12) := box27679_5_gram95_run32Rows.map Grid.ofRows
private theorem box27679_5_gram95_run32_eq : (box27679_5_gram95_run0.bind (run row27679Orientation.signs 7 0x716575a3a352a3716197a387a187)) = box27679_5_gram95_run32 := by decide +kernel

private theorem box27679_5_gram95_run : box27679_5_gram93_right.bind (run row27679Orientation.signs 39 0x716575a3a352a3716197a387a1875296a895a17575a3987375637632987195718571a9b092703270974085a7a897a397a097a387a087b08475a3a973817380737563763298718471974173417041) = box27679_5_gram95_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x716575a3a352a3716197a387a1875296a895a17575a3987375637632987195718571a9b092703270974085a7a897a397a097a387a087b08475a3a973817380737563763298718471974173417041 box27679_5_gram95_run0_eq (box27679_5_gram95_run32_eq)

def box27679_5_gram95 : Tree 12 := .close 39 0x716575a3a352a3716197a387a1875296a895a17575a3987375637632987195718571a9b092703270974085a7a897a397a097a387a087b08475a3a973817380737563763298718471974173417041
private theorem box27679_5_gram95_checked : box27679_5_gram95.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram93_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram95_run (by decide +kernel)

def box27679_5_gram93 : Tree 12 := .split 21 0xb490a387b084a897a397987184719741327097409140b083817380739843914390438043734170414031 1 7 (-95576386329905) box27679_5_gram94 box27679_5_gram95
private theorem box27679_5_gram93_checked : box27679_5_gram93.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram92_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram93_run box27679_5_gram93_left_eq box27679_5_gram93_right_eq box27679_5_gram94_checked box27679_5_gram95_checked

private def box27679_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram92_right.bind (run row27679Orientation.signs 10 0xa897987197413270974091409143904370414031))).map Grid.toRows)
private def box27679_5_gram96_run0 : Option (Grid 12) := box27679_5_gram96_run0Rows.map Grid.ofRows
private theorem box27679_5_gram96_run0_eq : (box27679_5_gram92_right.bind (run row27679Orientation.signs 10 0xa897987197413270974091409143904370414031)) = box27679_5_gram96_run0 := by decide +kernel

private theorem box27679_5_gram96_run : box27679_5_gram92_right.bind (run row27679Orientation.signs 10 0xa897987197413270974091409143904370414031) = box27679_5_gram96_run0 :=
  box27679_5_gram96_run0_eq

private def box27679_5_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram96_run0 0 0 1 7 (-95576386329905) false).map Grid.toRows)
private def box27679_5_gram96_left : Option (Grid 12) := box27679_5_gram96_leftRows.map Grid.ofRows
private theorem box27679_5_gram96_left_eq : splitChild? row27679Orientation.signs box27679_5_gram96_run0 0 0 1 7 (-95576386329905) false = box27679_5_gram96_left := by decide +kernel

private def box27679_5_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram96_run0 0 0 1 7 (-95576386329905) true).map Grid.toRows)
private def box27679_5_gram96_right : Option (Grid 12) := box27679_5_gram96_rightRows.map Grid.ofRows
private theorem box27679_5_gram96_right_eq : splitChild? row27679Orientation.signs box27679_5_gram96_run0 0 0 1 7 (-95576386329905) true = box27679_5_gram96_right := by decide +kernel

private def box27679_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram96_left.bind (run row27679Orientation.signs 32 0x753253717351325175415431523153a7a38775965296a365a85475a3a673a47395718571a4715471a32185a7a897a387a17575a32173756376329871927032709740a897a397a387974173417041))).map Grid.toRows)
private def box27679_5_gram97_run0 : Option (Grid 12) := box27679_5_gram97_run0Rows.map Grid.ofRows
private theorem box27679_5_gram97_run0_eq : (box27679_5_gram96_left.bind (run row27679Orientation.signs 32 0x753253717351325175415431523153a7a38775965296a365a85475a3a673a47395718571a4715471a32185a7a897a387a17575a32173756376329871927032709740a897a397a387974173417041)) = box27679_5_gram97_run0 := by decide +kernel

private def box27679_5_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram97_run0.bind (run row27679Orientation.signs 7 0x7532537173513251754154315231))).map Grid.toRows)
private def box27679_5_gram97_run32 : Option (Grid 12) := box27679_5_gram97_run32Rows.map Grid.ofRows
private theorem box27679_5_gram97_run32_eq : (box27679_5_gram97_run0.bind (run row27679Orientation.signs 7 0x7532537173513251754154315231)) = box27679_5_gram97_run32 := by decide +kernel

private theorem box27679_5_gram97_run : box27679_5_gram96_left.bind (run row27679Orientation.signs 39 0x753253717351325175415431523153a7a38775965296a365a85475a3a673a47395718571a4715471a32185a7a897a387a17575a32173756376329871927032709740a897a397a387974173417041) = box27679_5_gram97_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x753253717351325175415431523153a7a38775965296a365a85475a3a673a47395718571a4715471a32185a7a897a387a17575a32173756376329871927032709740a897a397a387974173417041 box27679_5_gram97_run0_eq (box27679_5_gram97_run32_eq)

def box27679_5_gram97 : Tree 12 := .close 39 0x753253717351325175415431523153a7a38775965296a365a85475a3a673a47395718571a4715471a32185a7a897a387a17575a32173756376329871927032709740a897a397a387974173417041
private theorem box27679_5_gram97_checked : box27679_5_gram97.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram96_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram97_run (by decide +kernel)

private def box27679_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram96_right.bind (run row27679Orientation.signs 22 0x719661a5a673a173a371a321a387a17575a3217375637632a1323270a897a397a38721739871974173417041))).map Grid.toRows)
private def box27679_5_gram98_run0 : Option (Grid 12) := box27679_5_gram98_run0Rows.map Grid.ofRows
private theorem box27679_5_gram98_run0_eq : (box27679_5_gram96_right.bind (run row27679Orientation.signs 22 0x719661a5a673a173a371a321a387a17575a3217375637632a1323270a897a397a38721739871974173417041)) = box27679_5_gram98_run0 := by decide +kernel

private theorem box27679_5_gram98_run : box27679_5_gram96_right.bind (run row27679Orientation.signs 22 0x719661a5a673a173a371a321a387a17575a3217375637632a1323270a897a397a38721739871974173417041) = box27679_5_gram98_run0 :=
  box27679_5_gram98_run0_eq

def box27679_5_gram98 : Tree 12 := .close 22 0x719661a5a673a173a371a321a387a17575a3217375637632a1323270a897a397a38721739871974173417041
private theorem box27679_5_gram98_checked : box27679_5_gram98.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram96_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram98_run (by decide +kernel)

def box27679_5_gram96 : Tree 12 := .split 10 0xa897987197413270974091409143904370414031 1 7 (-95576386329905) box27679_5_gram97 box27679_5_gram98
private theorem box27679_5_gram96_checked : box27679_5_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram92_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram96_run box27679_5_gram96_left_eq box27679_5_gram96_right_eq box27679_5_gram97_checked box27679_5_gram98_checked

def box27679_5_gram92 : Tree 12 := .split 2 0x76537031 3 4 (155535069951680) box27679_5_gram93 box27679_5_gram96
private theorem box27679_5_gram92_checked : box27679_5_gram92.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram91_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram92_run box27679_5_gram92_left_eq box27679_5_gram92_right_eq box27679_5_gram93_checked box27679_5_gram96_checked

private def box27679_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram91_right.bind (run row27679Orientation.signs 2 0x76537031))).map Grid.toRows)
private def box27679_5_gram99_run0 : Option (Grid 12) := box27679_5_gram99_run0Rows.map Grid.ofRows
private theorem box27679_5_gram99_run0_eq : (box27679_5_gram91_right.bind (run row27679Orientation.signs 2 0x76537031)) = box27679_5_gram99_run0 := by decide +kernel

private theorem box27679_5_gram99_run : box27679_5_gram91_right.bind (run row27679Orientation.signs 2 0x76537031) = box27679_5_gram99_run0 :=
  box27679_5_gram99_run0_eq

private def box27679_5_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram99_run0 0 0 3 4 (155535069951680) false).map Grid.toRows)
private def box27679_5_gram99_left : Option (Grid 12) := box27679_5_gram99_leftRows.map Grid.ofRows
private theorem box27679_5_gram99_left_eq : splitChild? row27679Orientation.signs box27679_5_gram99_run0 0 0 3 4 (155535069951680) false = box27679_5_gram99_left := by decide +kernel

private def box27679_5_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram99_run0 0 0 3 4 (155535069951680) true).map Grid.toRows)
private def box27679_5_gram99_right : Option (Grid 12) := box27679_5_gram99_rightRows.map Grid.ofRows
private theorem box27679_5_gram99_right_eq : splitChild? row27679Orientation.signs box27679_5_gram99_run0 0 0 3 4 (155535069951680) true = box27679_5_gram99_right := by decide +kernel

private def box27679_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram99_left.bind (run row27679Orientation.signs 17 0xa387a8979840a3978471974132709140817380739843914390438043734170414031))).map Grid.toRows)
private def box27679_5_gram100_run0 : Option (Grid 12) := box27679_5_gram100_run0Rows.map Grid.ofRows
private theorem box27679_5_gram100_run0_eq : (box27679_5_gram99_left.bind (run row27679Orientation.signs 17 0xa387a8979840a3978471974132709140817380739843914390438043734170414031)) = box27679_5_gram100_run0 := by decide +kernel

private theorem box27679_5_gram100_run : box27679_5_gram99_left.bind (run row27679Orientation.signs 17 0xa387a8979840a3978471974132709140817380739843914390438043734170414031) = box27679_5_gram100_run0 :=
  box27679_5_gram100_run0_eq

private def box27679_5_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram100_run0 0 0 1 7 (-85364008717609) false).map Grid.toRows)
private def box27679_5_gram100_left : Option (Grid 12) := box27679_5_gram100_leftRows.map Grid.ofRows
private theorem box27679_5_gram100_left_eq : splitChild? row27679Orientation.signs box27679_5_gram100_run0 0 0 1 7 (-85364008717609) false = box27679_5_gram100_left := by decide +kernel

private def box27679_5_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram100_run0 0 0 1 7 (-85364008717609) true).map Grid.toRows)
private def box27679_5_gram100_right : Option (Grid 12) := box27679_5_gram100_rightRows.map Grid.ofRows
private theorem box27679_5_gram100_right_eq : splitChild? row27679Orientation.signs box27679_5_gram100_run0 0 0 1 7 (-85364008717609) true = box27679_5_gram100_right := by decide +kernel

private def box27679_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram100_left.bind (run row27679Orientation.signs 32 0xa751753153a7a387a1877596a895a175a365a9739873a673857375637632987195718571a8213270974085a7a897a39775a382738173217375637632974173417041))).map Grid.toRows)
private def box27679_5_gram101_run0 : Option (Grid 12) := box27679_5_gram101_run0Rows.map Grid.ofRows
private theorem box27679_5_gram101_run0_eq : (box27679_5_gram100_left.bind (run row27679Orientation.signs 32 0xa751753153a7a387a1877596a895a175a365a9739873a673857375637632987195718571a8213270974085a7a897a39775a382738173217375637632974173417041)) = box27679_5_gram101_run0 := by decide +kernel

private def box27679_5_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram101_run0.bind (run row27679Orientation.signs 1 0xa751))).map Grid.toRows)
private def box27679_5_gram101_run32 : Option (Grid 12) := box27679_5_gram101_run32Rows.map Grid.ofRows
private theorem box27679_5_gram101_run32_eq : (box27679_5_gram101_run0.bind (run row27679Orientation.signs 1 0xa751)) = box27679_5_gram101_run32 := by decide +kernel

private theorem box27679_5_gram101_run : box27679_5_gram100_left.bind (run row27679Orientation.signs 33 0xa751753153a7a387a1877596a895a175a365a9739873a673857375637632987195718571a8213270974085a7a897a39775a382738173217375637632974173417041) = box27679_5_gram101_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0xa751753153a7a387a1877596a895a175a365a9739873a673857375637632987195718571a8213270974085a7a897a39775a382738173217375637632974173417041 box27679_5_gram101_run0_eq (box27679_5_gram101_run32_eq)

def box27679_5_gram101 : Tree 12 := .close 33 0xa751753153a7a387a1877596a895a175a365a9739873a673857375637632987195718571a8213270974085a7a897a39775a382738173217375637632974173417041
private theorem box27679_5_gram101_checked : box27679_5_gram101.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram100_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram101_run (by decide +kernel)

private def box27679_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram100_right.bind (run row27679Orientation.signs 30 0x7541543153a7a3877596a895a36575a3a9739873a673857375637632987195718571327085a7a897a397a38775a38173756376329871974173417041))).map Grid.toRows)
private def box27679_5_gram102_run0 : Option (Grid 12) := box27679_5_gram102_run0Rows.map Grid.ofRows
private theorem box27679_5_gram102_run0_eq : (box27679_5_gram100_right.bind (run row27679Orientation.signs 30 0x7541543153a7a3877596a895a36575a3a9739873a673857375637632987195718571327085a7a897a397a38775a38173756376329871974173417041)) = box27679_5_gram102_run0 := by decide +kernel

private theorem box27679_5_gram102_run : box27679_5_gram100_right.bind (run row27679Orientation.signs 30 0x7541543153a7a3877596a895a36575a3a9739873a673857375637632987195718571327085a7a897a397a38775a38173756376329871974173417041) = box27679_5_gram102_run0 :=
  box27679_5_gram102_run0_eq

def box27679_5_gram102 : Tree 12 := .close 30 0x7541543153a7a3877596a895a36575a3a9739873a673857375637632987195718571327085a7a897a397a38775a38173756376329871974173417041
private theorem box27679_5_gram102_checked : box27679_5_gram102.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram100_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram102_run (by decide +kernel)

def box27679_5_gram100 : Tree 12 := .split 17 0xa387a8979840a3978471974132709140817380739843914390438043734170414031 1 7 (-85364008717609) box27679_5_gram101 box27679_5_gram102
private theorem box27679_5_gram100_checked : box27679_5_gram100.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram99_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram100_run box27679_5_gram100_left_eq box27679_5_gram100_right_eq box27679_5_gram101_checked box27679_5_gram102_checked

private def box27679_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram99_right.bind (run row27679Orientation.signs 7 0xa897987197419140914390434031))).map Grid.toRows)
private def box27679_5_gram103_run0 : Option (Grid 12) := box27679_5_gram103_run0Rows.map Grid.ofRows
private theorem box27679_5_gram103_run0_eq : (box27679_5_gram99_right.bind (run row27679Orientation.signs 7 0xa897987197419140914390434031)) = box27679_5_gram103_run0 := by decide +kernel

private theorem box27679_5_gram103_run : box27679_5_gram99_right.bind (run row27679Orientation.signs 7 0xa897987197419140914390434031) = box27679_5_gram103_run0 :=
  box27679_5_gram103_run0_eq

private def box27679_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram103_run0 0 0 1 7 (-85364008717609) false).map Grid.toRows)
private def box27679_5_gram103_left : Option (Grid 12) := box27679_5_gram103_leftRows.map Grid.ofRows
private theorem box27679_5_gram103_left_eq : splitChild? row27679Orientation.signs box27679_5_gram103_run0 0 0 1 7 (-85364008717609) false = box27679_5_gram103_left := by decide +kernel

private def box27679_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram103_run0 0 0 1 7 (-85364008717609) true).map Grid.toRows)
private def box27679_5_gram103_right : Option (Grid 12) := box27679_5_gram103_rightRows.map Grid.ofRows
private theorem box27679_5_gram103_right_eq : splitChild? row27679Orientation.signs box27679_5_gram103_run0 0 0 1 7 (-85364008717609) true = box27679_5_gram103_right := by decide +kernel

private def box27679_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram103_left.bind (run row27679Orientation.signs 20 0x716575a3a3715371a3216197a387a17575a32173756376323270a897a397a3879871974173417041))).map Grid.toRows)
private def box27679_5_gram104_run0 : Option (Grid 12) := box27679_5_gram104_run0Rows.map Grid.ofRows
private theorem box27679_5_gram104_run0_eq : (box27679_5_gram103_left.bind (run row27679Orientation.signs 20 0x716575a3a3715371a3216197a387a17575a32173756376323270a897a397a3879871974173417041)) = box27679_5_gram104_run0 := by decide +kernel

private theorem box27679_5_gram104_run : box27679_5_gram103_left.bind (run row27679Orientation.signs 20 0x716575a3a3715371a3216197a387a17575a32173756376323270a897a397a3879871974173417041) = box27679_5_gram104_run0 :=
  box27679_5_gram104_run0_eq

def box27679_5_gram104 : Tree 12 := .close 20 0x716575a3a3715371a3216197a387a17575a32173756376323270a897a397a3879871974173417041
private theorem box27679_5_gram104_checked : box27679_5_gram104.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram103_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram104_run (by decide +kernel)

private def box27679_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram103_right.bind (run row27679Orientation.signs 20 0x716575a3a37153716197a387a365a16575a3a6736173756376323270a897a397a387974173417041))).map Grid.toRows)
private def box27679_5_gram105_run0 : Option (Grid 12) := box27679_5_gram105_run0Rows.map Grid.ofRows
private theorem box27679_5_gram105_run0_eq : (box27679_5_gram103_right.bind (run row27679Orientation.signs 20 0x716575a3a37153716197a387a365a16575a3a6736173756376323270a897a397a387974173417041)) = box27679_5_gram105_run0 := by decide +kernel

private theorem box27679_5_gram105_run : box27679_5_gram103_right.bind (run row27679Orientation.signs 20 0x716575a3a37153716197a387a365a16575a3a6736173756376323270a897a397a387974173417041) = box27679_5_gram105_run0 :=
  box27679_5_gram105_run0_eq

def box27679_5_gram105 : Tree 12 := .close 20 0x716575a3a37153716197a387a365a16575a3a6736173756376323270a897a397a387974173417041
private theorem box27679_5_gram105_checked : box27679_5_gram105.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram103_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram105_run (by decide +kernel)

def box27679_5_gram103 : Tree 12 := .split 7 0xa897987197419140914390434031 1 7 (-85364008717609) box27679_5_gram104 box27679_5_gram105
private theorem box27679_5_gram103_checked : box27679_5_gram103.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram99_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram103_run box27679_5_gram103_left_eq box27679_5_gram103_right_eq box27679_5_gram104_checked box27679_5_gram105_checked

def box27679_5_gram99 : Tree 12 := .split 2 0x76537031 3 4 (155535069951680) box27679_5_gram100 box27679_5_gram103
private theorem box27679_5_gram99_checked : box27679_5_gram99.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram91_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram99_run box27679_5_gram99_left_eq box27679_5_gram99_right_eq box27679_5_gram100_checked box27679_5_gram103_checked

def box27679_5_gram91 : Tree 12 := .split 1 0x7341 1 7 (-90470197523757) box27679_5_gram92 box27679_5_gram99
private theorem box27679_5_gram91_checked : box27679_5_gram91.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram81_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram91_run box27679_5_gram91_left_eq box27679_5_gram91_right_eq box27679_5_gram92_checked box27679_5_gram99_checked

def box27679_5_gram81 : Tree 12 := .split 0 0x0 3 4 (145441184225994) box27679_5_gram82 box27679_5_gram91
theorem box27679_5_gram81_checked : box27679_5_gram81.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram80_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram81_run box27679_5_gram81_left_eq box27679_5_gram81_right_eq box27679_5_gram82_checked box27679_5_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
