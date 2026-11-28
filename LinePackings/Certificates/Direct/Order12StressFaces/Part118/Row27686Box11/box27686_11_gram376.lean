module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram366_right.bind (run row27686Orientation.signs 6 0x9541a93192305471437575a3))).map Grid.toRows)
private def box27686_11_gram376_run0 : Option (Grid 12) := box27686_11_gram376_run0Rows.map Grid.ofRows
private theorem box27686_11_gram376_run0_eq : (box27686_11_gram366_right.bind (run row27686Orientation.signs 6 0x9541a93192305471437575a3)) = box27686_11_gram376_run0 := by decide +kernel

private theorem box27686_11_gram376_run : box27686_11_gram366_right.bind (run row27686Orientation.signs 6 0x9541a93192305471437575a3) = box27686_11_gram376_run0 :=
  box27686_11_gram376_run0_eq

private def box27686_11_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram376_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram376_left : Option (Grid 12) := box27686_11_gram376_leftRows.map Grid.ofRows
private theorem box27686_11_gram376_left_eq : splitChild? row27686Orientation.signs box27686_11_gram376_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram376_left := by decide +kernel

private def box27686_11_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram376_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram376_right : Option (Grid 12) := box27686_11_gram376_rightRows.map Grid.ofRows
private theorem box27686_11_gram376_right_eq : splitChild? row27686Orientation.signs box27686_11_gram376_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram376_right := by decide +kernel

private def box27686_11_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram376_left.bind (run row27686Orientation.signs 3 0x504140314371))).map Grid.toRows)
private def box27686_11_gram377_run0 : Option (Grid 12) := box27686_11_gram377_run0Rows.map Grid.ofRows
private theorem box27686_11_gram377_run0_eq : (box27686_11_gram376_left.bind (run row27686Orientation.signs 3 0x504140314371)) = box27686_11_gram377_run0 := by decide +kernel

private theorem box27686_11_gram377_run : box27686_11_gram376_left.bind (run row27686Orientation.signs 3 0x504140314371) = box27686_11_gram377_run0 :=
  box27686_11_gram377_run0_eq

private def box27686_11_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram377_run0 0 0 1 10 (177437511524321) false).map Grid.toRows)
private def box27686_11_gram377_left : Option (Grid 12) := box27686_11_gram377_leftRows.map Grid.ofRows
private theorem box27686_11_gram377_left_eq : splitChild? row27686Orientation.signs box27686_11_gram377_run0 0 0 1 10 (177437511524321) false = box27686_11_gram377_left := by decide +kernel

private def box27686_11_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram377_run0 0 0 1 10 (177437511524321) true).map Grid.toRows)
private def box27686_11_gram377_right : Option (Grid 12) := box27686_11_gram377_rightRows.map Grid.ofRows
private theorem box27686_11_gram377_right_eq : splitChild? row27686Orientation.signs box27686_11_gram377_run0 0 0 1 10 (177437511524321) true = box27686_11_gram377_right := by decide +kernel

private def box27686_11_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram377_left.bind (run row27686Orientation.signs 9 0x98a3a94084a787a387a1a471a051a341a031))).map Grid.toRows)
private def box27686_11_gram378_run0 : Option (Grid 12) := box27686_11_gram378_run0Rows.map Grid.ofRows
private theorem box27686_11_gram378_run0_eq : (box27686_11_gram377_left.bind (run row27686Orientation.signs 9 0x98a3a94084a787a387a1a471a051a341a031)) = box27686_11_gram378_run0 := by decide +kernel

private theorem box27686_11_gram378_run : box27686_11_gram377_left.bind (run row27686Orientation.signs 9 0x98a3a94084a787a387a1a471a051a341a031) = box27686_11_gram378_run0 :=
  box27686_11_gram378_run0_eq

private def box27686_11_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram378_run0 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram378_left : Option (Grid 12) := box27686_11_gram378_leftRows.map Grid.ofRows
private theorem box27686_11_gram378_left_eq : splitChild? row27686Orientation.signs box27686_11_gram378_run0 0 0 3 7 (1871769474066) false = box27686_11_gram378_left := by decide +kernel

private def box27686_11_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram378_run0 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram378_right : Option (Grid 12) := box27686_11_gram378_rightRows.map Grid.ofRows
private theorem box27686_11_gram378_right_eq : splitChild? row27686Orientation.signs box27686_11_gram378_run0 0 0 3 7 (1871769474066) true = box27686_11_gram378_right := by decide +kernel

private def box27686_11_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram378_left.bind (run row27686Orientation.signs 6 0x4031327075a3914343717031))).map Grid.toRows)
private def box27686_11_gram379_run0 : Option (Grid 12) := box27686_11_gram379_run0Rows.map Grid.ofRows
private theorem box27686_11_gram379_run0_eq : (box27686_11_gram378_left.bind (run row27686Orientation.signs 6 0x4031327075a3914343717031)) = box27686_11_gram379_run0 := by decide +kernel

private theorem box27686_11_gram379_run : box27686_11_gram378_left.bind (run row27686Orientation.signs 6 0x4031327075a3914343717031) = box27686_11_gram379_run0 :=
  box27686_11_gram379_run0_eq

private def box27686_11_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram379_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram379_left : Option (Grid 12) := box27686_11_gram379_leftRows.map Grid.ofRows
private theorem box27686_11_gram379_left_eq : splitChild? row27686Orientation.signs box27686_11_gram379_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram379_left := by decide +kernel

private def box27686_11_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram379_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram379_right : Option (Grid 12) := box27686_11_gram379_rightRows.map Grid.ofRows
private theorem box27686_11_gram379_right_eq : splitChild? row27686Orientation.signs box27686_11_gram379_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram379_right := by decide +kernel

private def box27686_11_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram379_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b5735273ba81b781b7a8b398b198b193ba8398739173817397409140b39875a390a387939873a273217340313270a9409840974087a38493a983a0738073a4718471a371437197417031))).map Grid.toRows)
private def box27686_11_gram380_run0 : Option (Grid 12) := box27686_11_gram380_run0Rows.map Grid.ofRows
private theorem box27686_11_gram380_run0_eq : (box27686_11_gram379_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b5735273ba81b781b7a8b398b198b193ba8398739173817397409140b39875a390a387939873a273217340313270a9409840974087a38493a983a0738073a4718471a371437197417031)) = box27686_11_gram380_run0 := by decide +kernel

private def box27686_11_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram380_run0.bind (run row27686Orientation.signs 8 0xa15252b6b2a3b5735273ba81b781b7a8))).map Grid.toRows)
private def box27686_11_gram380_run32 : Option (Grid 12) := box27686_11_gram380_run32Rows.map Grid.ofRows
private theorem box27686_11_gram380_run32_eq : (box27686_11_gram380_run0.bind (run row27686Orientation.signs 8 0xa15252b6b2a3b5735273ba81b781b7a8)) = box27686_11_gram380_run32 := by decide +kernel

private theorem box27686_11_gram380_run : box27686_11_gram379_left.bind (run row27686Orientation.signs 40 0xa15252b6b2a3b5735273ba81b781b7a8b398b198b193ba8398739173817397409140b39875a390a387939873a273217340313270a9409840974087a38493a983a0738073a4718471a371437197417031) = box27686_11_gram380_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa15252b6b2a3b5735273ba81b781b7a8b398b198b193ba8398739173817397409140b39875a390a387939873a273217340313270a9409840974087a38493a983a0738073a4718471a371437197417031 box27686_11_gram380_run0_eq (box27686_11_gram380_run32_eq)

def box27686_11_gram380 : Tree 12 := .close 40 0xa15252b6b2a3b5735273ba81b781b7a8b398b198b193ba8398739173817397409140b39875a390a387939873a273217340313270a9409840974087a38493a983a0738073a4718471a371437197417031
private theorem box27686_11_gram380_checked : box27686_11_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram379_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram380_run (by decide +kernel)

private def box27686_11_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram379_right.bind (run row27686Orientation.signs 32 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940974061a5a675b26575a392a390a39873b573a2738273527381732173a65376926352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a073507387a175a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_11_gram381_run0 : Option (Grid 12) := box27686_11_gram381_run0Rows.map Grid.ofRows
private theorem box27686_11_gram381_run0_eq : (box27686_11_gram379_right.bind (run row27686Orientation.signs 32 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940974061a5a675b26575a392a390a39873b573a2738273527381732173a65376926352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a073507387a175a1a4718471a3715371437197417031)) = box27686_11_gram381_run0 := by decide +kernel

private def box27686_11_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram381_run0.bind (run row27686Orientation.signs 32 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940974061a5a675b26575a392a390a39873b573a2738273527381732173a65376926352605282a15371a051503192a032a0a94097406320b398b79475a390a39783))).map Grid.toRows)
private def box27686_11_gram381_run32 : Option (Grid 12) := box27686_11_gram381_run32Rows.map Grid.ofRows
private theorem box27686_11_gram381_run32_eq : (box27686_11_gram381_run0.bind (run row27686Orientation.signs 32 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940974061a5a675b26575a392a390a39873b573a2738273527381732173a65376926352605282a15371a051503192a032a0a94097406320b398b79475a390a39783)) = box27686_11_gram381_run32 := by decide +kernel

private def box27686_11_gram381_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram381_run32.bind (run row27686Orientation.signs 19 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940))).map Grid.toRows)
private def box27686_11_gram381_run64 : Option (Grid 12) := box27686_11_gram381_run64Rows.map Grid.ofRows
private theorem box27686_11_gram381_run64_eq : (box27686_11_gram381_run32.bind (run row27686Orientation.signs 19 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940)) = box27686_11_gram381_run64 := by decide +kernel

private theorem box27686_11_gram381_run : box27686_11_gram379_right.bind (run row27686Orientation.signs 83 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940974061a5a675b26575a392a390a39873b573a2738273527381732173a65376926352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a073507387a175a1a4718471a3715371437197417031) = box27686_11_gram381_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940974061a5a675b26575a392a390a39873b573a2738273527381732173a65376926352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a073507387a175a1a4718471a3715371437197417031 box27686_11_gram381_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940974061a5a675b26575a392a390a39873b573a2738273527381732173a65376926352605282a15371a051503192a032a0a94097406320b398b79475a390a39783 box27686_11_gram381_run32_eq (box27686_11_gram381_run64_eq))

def box27686_11_gram381 : Tree 12 := .close 83 0x92659673975395626352763296b863b8b37592a39573a2735273b792862196a092a032a0a940974061a5a675b26575a392a390a39873b573a2738273527381732173a65376926352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a073507387a175a1a4718471a3715371437197417031
private theorem box27686_11_gram381_checked : box27686_11_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram379_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram381_run (by decide +kernel)

def box27686_11_gram379 : Tree 12 := .split 6 0x4031327075a3914343717031 1 7 (-101108986783526) box27686_11_gram380 box27686_11_gram381
private theorem box27686_11_gram379_checked : box27686_11_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram378_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram379_run box27686_11_gram379_left_eq box27686_11_gram379_right_eq box27686_11_gram380_checked box27686_11_gram381_checked

private def box27686_11_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram378_right.bind (run row27686Orientation.signs 1 0x97a3))).map Grid.toRows)
private def box27686_11_gram382_run0 : Option (Grid 12) := box27686_11_gram382_run0Rows.map Grid.ofRows
private theorem box27686_11_gram382_run0_eq : (box27686_11_gram378_right.bind (run row27686Orientation.signs 1 0x97a3)) = box27686_11_gram382_run0 := by decide +kernel

private theorem box27686_11_gram382_run : box27686_11_gram378_right.bind (run row27686Orientation.signs 1 0x97a3) = box27686_11_gram382_run0 :=
  box27686_11_gram382_run0_eq

private def box27686_11_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram382_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram382_left : Option (Grid 12) := box27686_11_gram382_leftRows.map Grid.ofRows
private theorem box27686_11_gram382_left_eq : splitChild? row27686Orientation.signs box27686_11_gram382_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram382_left := by decide +kernel

private def box27686_11_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram382_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram382_right : Option (Grid 12) := box27686_11_gram382_rightRows.map Grid.ofRows
private theorem box27686_11_gram382_right_eq : splitChild? row27686Orientation.signs box27686_11_gram382_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram382_right := by decide +kernel

private def box27686_11_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram382_left.bind (run row27686Orientation.signs 32 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b39852b6b265b2a39873b5735273ba32a05150319740b7a8b398b375b26575a38793ba83b7839873b5735273907353719740b398b79475a38793b7839783987390739740b39887a392a390a38793a98397839873a2735371a051a34140313270a9409840974087a375a38493a07380735073a4718471a37143717031))).map Grid.toRows)
private def box27686_11_gram383_run0 : Option (Grid 12) := box27686_11_gram383_run0Rows.map Grid.ofRows
private theorem box27686_11_gram383_run0_eq : (box27686_11_gram382_left.bind (run row27686Orientation.signs 32 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b39852b6b265b2a39873b5735273ba32a05150319740b7a8b398b375b26575a38793ba83b7839873b5735273907353719740b398b79475a38793b7839783987390739740b39887a392a390a38793a98397839873a2735371a051a34140313270a9409840974087a375a38493a07380735073a4718471a37143717031)) = box27686_11_gram383_run0 := by decide +kernel

private def box27686_11_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram383_run0.bind (run row27686Orientation.signs 32 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b39852b6b265b2a39873b5735273ba32a05150319740b7a8b398b375b26575a38793ba83b7839873b5735273907353719740b398b79475a38793b783))).map Grid.toRows)
private def box27686_11_gram383_run32 : Option (Grid 12) := box27686_11_gram383_run32Rows.map Grid.ofRows
private theorem box27686_11_gram383_run32_eq : (box27686_11_gram383_run0.bind (run row27686Orientation.signs 32 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b39852b6b265b2a39873b5735273ba32a05150319740b7a8b398b375b26575a38793ba83b7839873b5735273907353719740b398b79475a38793b783)) = box27686_11_gram383_run32 := by decide +kernel

private def box27686_11_gram383_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram383_run32.bind (run row27686Orientation.signs 11 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0))).map Grid.toRows)
private def box27686_11_gram383_run64 : Option (Grid 12) := box27686_11_gram383_run64Rows.map Grid.ofRows
private theorem box27686_11_gram383_run64_eq : (box27686_11_gram383_run32.bind (run row27686Orientation.signs 11 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0)) = box27686_11_gram383_run64 := by decide +kernel

private theorem box27686_11_gram383_run : box27686_11_gram382_left.bind (run row27686Orientation.signs 75 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b39852b6b265b2a39873b5735273ba32a05150319740b7a8b398b375b26575a38793ba83b7839873b5735273907353719740b398b79475a38793b7839783987390739740b39887a392a390a38793a98397839873a2735371a051a34140313270a9409840974087a375a38493a07380735073a4718471a37143717031) = box27686_11_gram383_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b39852b6b265b2a39873b5735273ba32a05150319740b7a8b398b375b26575a38793ba83b7839873b5735273907353719740b398b79475a38793b7839783987390739740b39887a392a390a38793a98397839873a2735371a051a34140313270a9409840974087a375a38493a07380735073a4718471a37143717031 box27686_11_gram383_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b39852b6b265b2a39873b5735273ba32a05150319740b7a8b398b375b26575a38793ba83b7839873b5735273907353719740b398b79475a38793b783 box27686_11_gram383_run32_eq (box27686_11_gram383_run64_eq))

def box27686_11_gram383 : Tree 12 := .close 75 0xb562b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b39852b6b265b2a39873b5735273ba32a05150319740b7a8b398b375b26575a38793ba83b7839873b5735273907353719740b398b79475a38793b7839783987390739740b39887a392a390a38793a98397839873a2735371a051a34140313270a9409840974087a375a38493a07380735073a4718471a37143717031
private theorem box27686_11_gram383_checked : box27686_11_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram382_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram383_run (by decide +kernel)

private def box27686_11_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram382_right.bind (run row27686Orientation.signs 32 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651a621862192a032a0a9409740914061a592a390a376a282a1a0515031a62161a5a67575a39873a27382732173a6536352537132a0a9409740632075a390a3a273527360525371a051503132a0a94087a375a390a3a2735273a07350735371a34140313270a940984075a38493a983a07380739143a4718471a371537143717031))).map Grid.toRows)
private def box27686_11_gram384_run0 : Option (Grid 12) := box27686_11_gram384_run0Rows.map Grid.ofRows
private theorem box27686_11_gram384_run0_eq : (box27686_11_gram382_right.bind (run row27686Orientation.signs 32 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651a621862192a032a0a9409740914061a592a390a376a282a1a0515031a62161a5a67575a39873a27382732173a6536352537132a0a9409740632075a390a3a273527360525371a051503132a0a94087a375a390a3a2735273a07350735371a34140313270a940984075a38493a983a07380739143a4718471a371537143717031)) = box27686_11_gram384_run0 := by decide +kernel

private def box27686_11_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram384_run0.bind (run row27686Orientation.signs 32 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651a621862192a032a0a9409740914061a592a390a376a282a1a0515031a62161a5a67575a39873a27382732173a6536352537132a0a9409740632075a390a3a273))).map Grid.toRows)
private def box27686_11_gram384_run32 : Option (Grid 12) := box27686_11_gram384_run32Rows.map Grid.ofRows
private theorem box27686_11_gram384_run32_eq : (box27686_11_gram384_run0.bind (run row27686Orientation.signs 32 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651a621862192a032a0a9409740914061a592a390a376a282a1a0515031a62161a5a67575a39873a27382732173a6536352537132a0a9409740632075a390a3a273)) = box27686_11_gram384_run32 := by decide +kernel

private def box27686_11_gram384_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram384_run32.bind (run row27686Orientation.signs 32 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651))).map Grid.toRows)
private def box27686_11_gram384_run64 : Option (Grid 12) := box27686_11_gram384_run64Rows.map Grid.ofRows
private theorem box27686_11_gram384_run64_eq : (box27686_11_gram384_run32.bind (run row27686Orientation.signs 32 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651)) = box27686_11_gram384_run64 := by decide +kernel

private def box27686_11_gram384_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram384_run64.bind (run row27686Orientation.signs 2 0x76317690))).map Grid.toRows)
private def box27686_11_gram384_run96 : Option (Grid 12) := box27686_11_gram384_run96Rows.map Grid.ofRows
private theorem box27686_11_gram384_run96_eq : (box27686_11_gram384_run64.bind (run row27686Orientation.signs 2 0x76317690)) = box27686_11_gram384_run96 := by decide +kernel

private theorem box27686_11_gram384_run : box27686_11_gram382_right.bind (run row27686Orientation.signs 98 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651a621862192a032a0a9409740914061a592a390a376a282a1a0515031a62161a5a67575a39873a27382732173a6536352537132a0a9409740632075a390a3a273527360525371a051503132a0a94087a375a390a3a2735273a07350735371a34140313270a940984075a38493a983a07380739143a4718471a371537143717031) = box27686_11_gram384_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651a621862192a032a0a9409740914061a592a390a376a282a1a0515031a62161a5a67575a39873a27382732173a6536352537132a0a9409740632075a390a3a273527360525371a051503132a0a94087a375a390a3a2735273a07350735371a34140313270a940984075a38493a983a07380739143a4718471a371537143717031 box27686_11_gram384_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651a621862192a032a0a9409740914061a592a390a376a282a1a0515031a62161a5a67575a39873a27382732173a6536352537132a0a9409740632075a390a3a273 box27686_11_gram384_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651 box27686_11_gram384_run64_eq (box27686_11_gram384_run96_eq)))

def box27686_11_gram384 : Tree 12 := .close 98 0x76317690762063a960a996b863b8b39898b660529671a651862186b996b861a576929671a651a6218621974086b996b861a592a390a3a27382735273217376929671a651a621862192a032a0a9409740914061a592a390a376a282a1a0515031a62161a5a67575a39873a27382732173a6536352537132a0a9409740632075a390a3a273527360525371a051503132a0a94087a375a390a3a2735273a07350735371a34140313270a940984075a38493a983a07380739143a4718471a371537143717031
private theorem box27686_11_gram384_checked : box27686_11_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram382_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram384_run (by decide +kernel)

def box27686_11_gram382 : Tree 12 := .split 1 0x97a3 1 7 (-101108986783526) box27686_11_gram383 box27686_11_gram384
private theorem box27686_11_gram382_checked : box27686_11_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram378_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram382_run box27686_11_gram382_left_eq box27686_11_gram382_right_eq box27686_11_gram383_checked box27686_11_gram384_checked

def box27686_11_gram378 : Tree 12 := .split 9 0x98a3a94084a787a387a1a471a051a341a031 3 7 (1871769474066) box27686_11_gram379 box27686_11_gram382
private theorem box27686_11_gram378_checked : box27686_11_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram377_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram378_run box27686_11_gram378_left_eq box27686_11_gram378_right_eq box27686_11_gram379_checked box27686_11_gram382_checked

private def box27686_11_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram377_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_11_gram385_run0 : Option (Grid 12) := box27686_11_gram385_run0Rows.map Grid.ofRows
private theorem box27686_11_gram385_run0_eq : (box27686_11_gram377_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_11_gram385_run0 := by decide +kernel

private theorem box27686_11_gram385_run : box27686_11_gram377_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_11_gram385_run0 :=
  box27686_11_gram385_run0_eq

def box27686_11_gram385 : Tree 12 := .close 1 0xa031
private theorem box27686_11_gram385_checked : box27686_11_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram377_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram385_run (by decide +kernel)

def box27686_11_gram377 : Tree 12 := .split 3 0x504140314371 1 10 (177437511524321) box27686_11_gram378 box27686_11_gram385
private theorem box27686_11_gram377_checked : box27686_11_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram376_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram377_run box27686_11_gram377_left_eq box27686_11_gram377_right_eq box27686_11_gram378_checked box27686_11_gram385_checked

private def box27686_11_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram376_right.bind (run row27686Orientation.signs 20 0x63206052a273527332a075a350a3a273a341a031503140313270a173a073a471a371537143717031))).map Grid.toRows)
private def box27686_11_gram386_run0 : Option (Grid 12) := box27686_11_gram386_run0Rows.map Grid.ofRows
private theorem box27686_11_gram386_run0_eq : (box27686_11_gram376_right.bind (run row27686Orientation.signs 20 0x63206052a273527332a075a350a3a273a341a031503140313270a173a073a471a371537143717031)) = box27686_11_gram386_run0 := by decide +kernel

private theorem box27686_11_gram386_run : box27686_11_gram376_right.bind (run row27686Orientation.signs 20 0x63206052a273527332a075a350a3a273a341a031503140313270a173a073a471a371537143717031) = box27686_11_gram386_run0 :=
  box27686_11_gram386_run0_eq

private def box27686_11_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram386_run0 0 0 1 10 (171829590071543) false).map Grid.toRows)
private def box27686_11_gram386_left : Option (Grid 12) := box27686_11_gram386_leftRows.map Grid.ofRows
private theorem box27686_11_gram386_left_eq : splitChild? row27686Orientation.signs box27686_11_gram386_run0 0 0 1 10 (171829590071543) false = box27686_11_gram386_left := by decide +kernel

private def box27686_11_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram386_run0 0 0 1 10 (171829590071543) true).map Grid.toRows)
private def box27686_11_gram386_right : Option (Grid 12) := box27686_11_gram386_rightRows.map Grid.ofRows
private theorem box27686_11_gram386_right_eq : splitChild? row27686Orientation.signs box27686_11_gram386_run0 0 0 1 10 (171829590071543) true = box27686_11_gram386_right := by decide +kernel

private def box27686_11_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram386_left.bind (run row27686Orientation.signs 32 0x32a0a9409840213090a3a2735273a653635232a0a940a27352738471a051a03132a075a380a350a3a27387a1a051a341a03132a084a787a350a3a273a471a051a341a03132a0))).map Grid.toRows)
private def box27686_11_gram387_run0 : Option (Grid 12) := box27686_11_gram387_run0Rows.map Grid.ofRows
private theorem box27686_11_gram387_run0_eq : (box27686_11_gram386_left.bind (run row27686Orientation.signs 32 0x32a0a9409840213090a3a2735273a653635232a0a940a27352738471a051a03132a075a380a350a3a27387a1a051a341a03132a084a787a350a3a273a471a051a341a03132a0)) = box27686_11_gram387_run0 := by decide +kernel

private def box27686_11_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram387_run0.bind (run row27686Orientation.signs 3 0x32a0a9409840))).map Grid.toRows)
private def box27686_11_gram387_run32 : Option (Grid 12) := box27686_11_gram387_run32Rows.map Grid.ofRows
private theorem box27686_11_gram387_run32_eq : (box27686_11_gram387_run0.bind (run row27686Orientation.signs 3 0x32a0a9409840)) = box27686_11_gram387_run32 := by decide +kernel

private theorem box27686_11_gram387_run : box27686_11_gram386_left.bind (run row27686Orientation.signs 35 0x32a0a9409840213090a3a2735273a653635232a0a940a27352738471a051a03132a075a380a350a3a27387a1a051a341a03132a084a787a350a3a273a471a051a341a03132a0) = box27686_11_gram387_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x32a0a9409840213090a3a2735273a653635232a0a940a27352738471a051a03132a075a380a350a3a27387a1a051a341a03132a084a787a350a3a273a471a051a341a03132a0 box27686_11_gram387_run0_eq (box27686_11_gram387_run32_eq)

private def box27686_11_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram387_run32 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram387_left : Option (Grid 12) := box27686_11_gram387_leftRows.map Grid.ofRows
private theorem box27686_11_gram387_left_eq : splitChild? row27686Orientation.signs box27686_11_gram387_run32 0 0 3 7 (1871769474066) false = box27686_11_gram387_left := by decide +kernel

private def box27686_11_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram387_run32 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram387_right : Option (Grid 12) := box27686_11_gram387_rightRows.map Grid.ofRows
private theorem box27686_11_gram387_right_eq : splitChild? row27686Orientation.signs box27686_11_gram387_run32 0 0 3 7 (1871769474066) true = box27686_11_gram387_right := by decide +kernel

private def box27686_11_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram387_left.bind (run row27686Orientation.signs 32 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a9539753956263526052763254716371a34150314031862196a092a032a0a9409840954061a5a67575a392a321a390a380a38493a2738273527381732173a073807363526052763287a1a47184715471a37153714371703150314031a62132a0a94098402130321081a761a5a67587a375a371a390a38493a27352732173a0736352537143717031))).map Grid.toRows)
private def box27686_11_gram388_run0 : Option (Grid 12) := box27686_11_gram388_run0Rows.map Grid.ofRows
private theorem box27686_11_gram388_run0_eq : (box27686_11_gram387_left.bind (run row27686Orientation.signs 32 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a9539753956263526052763254716371a34150314031862196a092a032a0a9409840954061a5a67575a392a321a390a380a38493a2738273527381732173a073807363526052763287a1a47184715471a37153714371703150314031a62132a0a94098402130321081a761a5a67587a375a371a390a38493a27352732173a0736352537143717031)) = box27686_11_gram388_run0 := by decide +kernel

private def box27686_11_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram388_run0.bind (run row27686Orientation.signs 32 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a9539753956263526052763254716371a34150314031862196a092a032a0a9409840954061a5a67575a392a321a390a380a38493a2738273527381732173a0738073635260527632))).map Grid.toRows)
private def box27686_11_gram388_run32 : Option (Grid 12) := box27686_11_gram388_run32Rows.map Grid.ofRows
private theorem box27686_11_gram388_run32_eq : (box27686_11_gram388_run0.bind (run row27686Orientation.signs 32 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a9539753956263526052763254716371a34150314031862196a092a032a0a9409840954061a5a67575a392a321a390a380a38493a2738273527381732173a0738073635260527632)) = box27686_11_gram388_run32 := by decide +kernel

private def box27686_11_gram388_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram388_run32.bind (run row27686Orientation.signs 20 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a953975395626352))).map Grid.toRows)
private def box27686_11_gram388_run64 : Option (Grid 12) := box27686_11_gram388_run64Rows.map Grid.ofRows
private theorem box27686_11_gram388_run64_eq : (box27686_11_gram388_run32.bind (run row27686Orientation.signs 20 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a953975395626352)) = box27686_11_gram388_run64 := by decide +kernel

private theorem box27686_11_gram388_run : box27686_11_gram387_left.bind (run row27686Orientation.signs 84 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a9539753956263526052763254716371a34150314031862196a092a032a0a9409840954061a5a67575a392a321a390a380a38493a2738273527381732173a073807363526052763287a1a47184715471a37153714371703150314031a62132a0a94098402130321081a761a5a67587a375a371a390a38493a27352732173a0736352537143717031) = box27686_11_gram388_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a9539753956263526052763254716371a34150314031862196a092a032a0a9409840954061a5a67575a392a321a390a380a38493a2738273527381732173a073807363526052763287a1a47184715471a37153714371703150314031a62132a0a94098402130321081a761a5a67587a375a371a390a38493a27352732173a0736352537143717031 box27686_11_gram388_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a9539753956263526052763254716371a34150314031862196a092a032a0a9409840954061a5a67575a392a321a390a380a38493a2738273527381732173a0738073635260527632 box27686_11_gram388_run32_eq (box27686_11_gram388_run64_eq))

def box27686_11_gram388 : Tree 12 := .close 84 0xa651a6906190a960914060a996b898b696a561a5a6759574917475a390a3a693a9539753956263526052763254716371a34150314031862196a092a032a0a9409840954061a5a67575a392a321a390a380a38493a2738273527381732173a073807363526052763287a1a47184715471a37153714371703150314031a62132a0a94098402130321081a761a5a67587a375a371a390a38493a27352732173a0736352537143717031
private theorem box27686_11_gram388_checked : box27686_11_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram387_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram388_run (by decide +kernel)

private def box27686_11_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram387_right.bind (run row27686Orientation.signs 32 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a184715471a651a031a621862196a032a0a9409840213061a5a67587a375a390a380a38493a27382735273817363526052763287a182a18471a341a0314031a62132a0a9409840213043a761a587a375a390a38493a273527381732173a0736352a3414031a62132a0a94043a761a5a67587a375a3a27352732173a07380737031))).map Grid.toRows)
private def box27686_11_gram389_run0 : Option (Grid 12) := box27686_11_gram389_run0Rows.map Grid.ofRows
private theorem box27686_11_gram389_run0_eq : (box27686_11_gram387_right.bind (run row27686Orientation.signs 32 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a184715471a651a031a621862196a032a0a9409840213061a5a67587a375a390a380a38493a27382735273817363526052763287a182a18471a341a0314031a62132a0a9409840213043a761a587a375a390a38493a273527381732173a0736352a3414031a62132a0a94043a761a5a67587a375a3a27352732173a07380737031)) = box27686_11_gram389_run0 := by decide +kernel

private def box27686_11_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram389_run0.bind (run row27686Orientation.signs 32 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a184715471a651a031a621862196a032a0a9409840213061a5a67587a375a390a380a38493a27382735273817363526052763287a182a18471a341a0314031a621))).map Grid.toRows)
private def box27686_11_gram389_run32 : Option (Grid 12) := box27686_11_gram389_run32Rows.map Grid.ofRows
private theorem box27686_11_gram389_run32_eq : (box27686_11_gram389_run0.bind (run row27686Orientation.signs 32 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a184715471a651a031a621862196a032a0a9409840213061a5a67587a375a390a380a38493a27382735273817363526052763287a182a18471a341a0314031a621)) = box27686_11_gram389_run32 := by decide +kernel

private def box27686_11_gram389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram389_run32.bind (run row27686Orientation.signs 32 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a1))).map Grid.toRows)
private def box27686_11_gram389_run64 : Option (Grid 12) := box27686_11_gram389_run64Rows.map Grid.ofRows
private theorem box27686_11_gram389_run64_eq : (box27686_11_gram389_run32.bind (run row27686Orientation.signs 32 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a1)) = box27686_11_gram389_run64 := by decide +kernel

private def box27686_11_gram389_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram389_run64.bind (run row27686Orientation.signs 9 0xa965a97495749754a6935493a95397539562))).map Grid.toRows)
private def box27686_11_gram389_run96 : Option (Grid 12) := box27686_11_gram389_run96Rows.map Grid.ofRows
private theorem box27686_11_gram389_run96_eq : (box27686_11_gram389_run64.bind (run row27686Orientation.signs 9 0xa965a97495749754a6935493a95397539562)) = box27686_11_gram389_run96 := by decide +kernel

private theorem box27686_11_gram389_run : box27686_11_gram387_right.bind (run row27686Orientation.signs 105 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a184715471a651a031a621862196a032a0a9409840213061a5a67587a375a390a380a38493a27382735273817363526052763287a182a18471a341a0314031a62132a0a9409840213043a761a587a375a390a38493a273527381732173a0736352a3414031a62132a0a94043a761a5a67587a375a3a27352732173a07380737031) = box27686_11_gram389_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a184715471a651a031a621862196a032a0a9409840213061a5a67587a375a390a380a38493a27382735273817363526052763287a182a18471a341a0314031a62132a0a9409840213043a761a587a375a390a38493a273527381732173a0736352a3414031a62132a0a94043a761a5a67587a375a3a27352732173a07380737031 box27686_11_gram389_run0_eq (run_from_eq row27686Orientation.signs 32 41 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a184715471a651a031a621862196a032a0a9409840213061a5a67587a375a390a380a38493a27382735273817363526052763287a182a18471a341a0314031a621 box27686_11_gram389_run32_eq (run_from_eq row27686Orientation.signs 32 9 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a1 box27686_11_gram389_run64_eq (box27686_11_gram389_run96_eq)))

def box27686_11_gram389 : Tree 12 := .close 105 0xa965a97495749754a6935493a9539753956263526371a65196a0954096b898b661a592a3a651a621862196a092a032a0a9409840213086b996b861a590a380a3a273827352738173217380736052763287a184715471a651a031a621862196a032a0a9409840213061a5a67587a375a390a380a38493a27382735273817363526052763287a182a18471a341a0314031a62132a0a9409840213043a761a587a375a390a38493a273527381732173a0736352a3414031a62132a0a94043a761a5a67587a375a3a27352732173a07380737031
private theorem box27686_11_gram389_checked : box27686_11_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram387_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram389_run (by decide +kernel)

def box27686_11_gram387 : Tree 12 := .split 35 0x32a0a9409840213090a3a2735273a653635232a0a940a27352738471a051a03132a075a380a350a3a27387a1a051a341a03132a084a787a350a3a273a471a051a341a03132a0 3 7 (1871769474066) box27686_11_gram388 box27686_11_gram389
private theorem box27686_11_gram387_checked : box27686_11_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram386_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram387_run box27686_11_gram387_left_eq box27686_11_gram387_right_eq box27686_11_gram388_checked box27686_11_gram389_checked

private def box27686_11_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram386_right.bind (run row27686Orientation.signs 1 0x73a1))).map Grid.toRows)
private def box27686_11_gram390_run0 : Option (Grid 12) := box27686_11_gram390_run0Rows.map Grid.ofRows
private theorem box27686_11_gram390_run0_eq : (box27686_11_gram386_right.bind (run row27686Orientation.signs 1 0x73a1)) = box27686_11_gram390_run0 := by decide +kernel

private theorem box27686_11_gram390_run : box27686_11_gram386_right.bind (run row27686Orientation.signs 1 0x73a1) = box27686_11_gram390_run0 :=
  box27686_11_gram390_run0_eq

def box27686_11_gram390 : Tree 12 := .close 1 0x73a1
private theorem box27686_11_gram390_checked : box27686_11_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram386_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram390_run (by decide +kernel)

def box27686_11_gram386 : Tree 12 := .split 20 0x63206052a273527332a075a350a3a273a341a031503140313270a173a073a471a371537143717031 1 10 (171829590071543) box27686_11_gram387 box27686_11_gram390
private theorem box27686_11_gram386_checked : box27686_11_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram376_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram386_run box27686_11_gram386_left_eq box27686_11_gram386_right_eq box27686_11_gram387_checked box27686_11_gram390_checked

def box27686_11_gram376 : Tree 12 := .split 6 0x9541a93192305471437575a3 1 7 (-89453929917239) box27686_11_gram377 box27686_11_gram386
theorem box27686_11_gram376_checked : box27686_11_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram366_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram376_run box27686_11_gram376_left_eq box27686_11_gram376_right_eq box27686_11_gram377_checked box27686_11_gram386_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
