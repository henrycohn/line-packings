module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram1934_run : box27686_29_gram1933_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1933_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1933_left

private def box27686_29_gram1934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1933_left 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1934_left : Option (Grid 12) := box27686_29_gram1934_leftRows.map Grid.ofRows
private theorem box27686_29_gram1934_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1933_left 0 0 1 10 (108078129635756) false = box27686_29_gram1934_left := by decide +kernel

private def box27686_29_gram1934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1933_left 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1934_right : Option (Grid 12) := box27686_29_gram1934_rightRows.map Grid.ofRows
private theorem box27686_29_gram1934_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1933_left 0 0 1 10 (108078129635756) true = box27686_29_gram1934_right := by decide +kernel

private def box27686_29_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1934_left.bind (run row27686Orientation.signs 5 0xa94187a3a471a371a051))).map Grid.toRows)
private def box27686_29_gram1935_run0 : Option (Grid 12) := box27686_29_gram1935_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1935_run0_eq : (box27686_29_gram1934_left.bind (run row27686Orientation.signs 5 0xa94187a3a471a371a051)) = box27686_29_gram1935_run0 := by decide +kernel

private theorem box27686_29_gram1935_run : box27686_29_gram1934_left.bind (run row27686Orientation.signs 5 0xa94187a3a471a371a051) = box27686_29_gram1935_run0 :=
  box27686_29_gram1935_run0_eq

private def box27686_29_gram1935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1935_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram1935_left : Option (Grid 12) := box27686_29_gram1935_leftRows.map Grid.ofRows
private theorem box27686_29_gram1935_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1935_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram1935_left := by decide +kernel

private def box27686_29_gram1935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1935_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram1935_right : Option (Grid 12) := box27686_29_gram1935_rightRows.map Grid.ofRows
private theorem box27686_29_gram1935_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1935_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram1935_right := by decide +kernel

private def box27686_29_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1935_left.bind (run row27686Orientation.signs 32 0xa0848493807387a14391a481a0814081a47184714371719491748193978391838173807387a19741873184909174819397839173817387a1408184a7917497838173807387a198a08490a940984084a787a3a0738073a4718471a37187317031))).map Grid.toRows)
private def box27686_29_gram1936_run0 : Option (Grid 12) := box27686_29_gram1936_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1936_run0_eq : (box27686_29_gram1935_left.bind (run row27686Orientation.signs 32 0xa0848493807387a14391a481a0814081a47184714371719491748193978391838173807387a19741873184909174819397839173817387a1408184a7917497838173807387a198a08490a940984084a787a3a0738073a4718471a37187317031)) = box27686_29_gram1936_run0 := by decide +kernel

private def box27686_29_gram1936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1936_run0.bind (run row27686Orientation.signs 16 0xa0848493807387a14391a481a0814081a4718471437171949174819397839183))).map Grid.toRows)
private def box27686_29_gram1936_run32 : Option (Grid 12) := box27686_29_gram1936_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1936_run32_eq : (box27686_29_gram1936_run0.bind (run row27686Orientation.signs 16 0xa0848493807387a14391a481a0814081a4718471437171949174819397839183)) = box27686_29_gram1936_run32 := by decide +kernel

private theorem box27686_29_gram1936_run : box27686_29_gram1935_left.bind (run row27686Orientation.signs 48 0xa0848493807387a14391a481a0814081a47184714371719491748193978391838173807387a19741873184909174819397839173817387a1408184a7917497838173807387a198a08490a940984084a787a3a0738073a4718471a37187317031) = box27686_29_gram1936_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa0848493807387a14391a481a0814081a47184714371719491748193978391838173807387a19741873184909174819397839173817387a1408184a7917497838173807387a198a08490a940984084a787a3a0738073a4718471a37187317031 box27686_29_gram1936_run0_eq (box27686_29_gram1936_run32_eq)

def box27686_29_gram1936 : Tree 12 := .close 48 0xa0848493807387a14391a481a0814081a47184714371719491748193978391838173807387a19741873184909174819397839173817387a1408184a7917497838173807387a198a08490a940984084a787a3a0738073a4718471a37187317031
private theorem box27686_29_gram1936_checked : box27686_29_gram1936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1935_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1936_run (by decide +kernel)

private def box27686_29_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1935_right.bind (run row27686Orientation.signs 13 0x984084a78493807387a1983087a380a3a07375a1a471a3714371))).map Grid.toRows)
private def box27686_29_gram1937_run0 : Option (Grid 12) := box27686_29_gram1937_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1937_run0_eq : (box27686_29_gram1935_right.bind (run row27686Orientation.signs 13 0x984084a78493807387a1983087a380a3a07375a1a471a3714371)) = box27686_29_gram1937_run0 := by decide +kernel

private theorem box27686_29_gram1937_run : box27686_29_gram1935_right.bind (run row27686Orientation.signs 13 0x984084a78493807387a1983087a380a3a07375a1a471a3714371) = box27686_29_gram1937_run0 :=
  box27686_29_gram1937_run0_eq

private def box27686_29_gram1937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1937_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1937_left : Option (Grid 12) := box27686_29_gram1937_leftRows.map Grid.ofRows
private theorem box27686_29_gram1937_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1937_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1937_left := by decide +kernel

private def box27686_29_gram1937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1937_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1937_right : Option (Grid 12) := box27686_29_gram1937_rightRows.map Grid.ofRows
private theorem box27686_29_gram1937_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1937_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1937_right := by decide +kernel

private def box27686_29_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1937_left.bind (run row27686Orientation.signs 32 0x715252b6b2818271873121a0b198b597b1979174819397838273917387a1b781a081957197319840b198b197b184917497838173807387a1b78197318731b793b1938193b1839173b39891749783817387a19840819384a091749783a273527381732173807387a14031327084938193a0739143a37143717031))).map Grid.toRows)
private def box27686_29_gram1938_run0 : Option (Grid 12) := box27686_29_gram1938_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1938_run0_eq : (box27686_29_gram1937_left.bind (run row27686Orientation.signs 32 0x715252b6b2818271873121a0b198b597b1979174819397838273917387a1b781a081957197319840b198b197b184917497838173807387a1b78197318731b793b1938193b1839173b39891749783817387a19840819384a091749783a273527381732173807387a14031327084938193a0739143a37143717031)) = box27686_29_gram1938_run0 := by decide +kernel

private def box27686_29_gram1938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1938_run0.bind (run row27686Orientation.signs 29 0x715252b6b2818271873121a0b198b597b1979174819397838273917387a1b781a081957197319840b198b197b184917497838173807387a1b781))).map Grid.toRows)
private def box27686_29_gram1938_run32 : Option (Grid 12) := box27686_29_gram1938_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1938_run32_eq : (box27686_29_gram1938_run0.bind (run row27686Orientation.signs 29 0x715252b6b2818271873121a0b198b597b1979174819397838273917387a1b781a081957197319840b198b197b184917497838173807387a1b781)) = box27686_29_gram1938_run32 := by decide +kernel

private theorem box27686_29_gram1938_run : box27686_29_gram1937_left.bind (run row27686Orientation.signs 61 0x715252b6b2818271873121a0b198b597b1979174819397838273917387a1b781a081957197319840b198b197b184917497838173807387a1b78197318731b793b1938193b1839173b39891749783817387a19840819384a091749783a273527381732173807387a14031327084938193a0739143a37143717031) = box27686_29_gram1938_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x715252b6b2818271873121a0b198b597b1979174819397838273917387a1b781a081957197319840b198b197b184917497838173807387a1b78197318731b793b1938193b1839173b39891749783817387a19840819384a091749783a273527381732173807387a14031327084938193a0739143a37143717031 box27686_29_gram1938_run0_eq (box27686_29_gram1938_run32_eq)

def box27686_29_gram1938 : Tree 12 := .close 61 0x715252b6b2818271873121a0b198b597b1979174819397838273917387a1b781a081957197319840b198b197b184917497838173807387a1b78197318731b793b1938193b1839173b39891749783817387a19840819384a091749783a273527381732173807387a14031327084938193a0739143a37143717031
private theorem box27686_29_gram1938_checked : box27686_29_gram1938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1937_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1938_run (by decide +kernel)

private def box27686_29_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1937_right.bind (run row27686Orientation.signs 14 0x63727653637276536372765363722130403132706371537132717031))).map Grid.toRows)
private def box27686_29_gram1939_run0 : Option (Grid 12) := box27686_29_gram1939_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1939_run0_eq : (box27686_29_gram1937_right.bind (run row27686Orientation.signs 14 0x63727653637276536372765363722130403132706371537132717031)) = box27686_29_gram1939_run0 := by decide +kernel

private theorem box27686_29_gram1939_run : box27686_29_gram1937_right.bind (run row27686Orientation.signs 14 0x63727653637276536372765363722130403132706371537132717031) = box27686_29_gram1939_run0 :=
  box27686_29_gram1939_run0_eq

private def box27686_29_gram1939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1939_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1939_left : Option (Grid 12) := box27686_29_gram1939_leftRows.map Grid.ofRows
private theorem box27686_29_gram1939_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1939_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1939_left := by decide +kernel

private def box27686_29_gram1939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1939_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1939_right : Option (Grid 12) := box27686_29_gram1939_rightRows.map Grid.ofRows
private theorem box27686_29_gram1939_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1939_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1939_right := by decide +kernel

private def box27686_29_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1939_left.bind (run row27686Orientation.signs 32 0x21b66175b281762182a021a0b19861a59174b19381939783b18391838273817387a1a081a6219840b39891748193978391738173807376539843615287a152a1a27184a021a084909174978352738173a073807387a175a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram1940_run0 : Option (Grid 12) := box27686_29_gram1940_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1940_run0_eq : (box27686_29_gram1939_left.bind (run row27686Orientation.signs 32 0x21b66175b281762182a021a0b19861a59174b19381939783b18391838273817387a1a081a6219840b39891748193978391738173807376539843615287a152a1a27184a021a084909174978352738173a073807387a175a1a471a371a271a051)) = box27686_29_gram1940_run0 := by decide +kernel

private def box27686_29_gram1940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1940_run0.bind (run row27686Orientation.signs 16 0x21b66175b281762182a021a0b19861a59174b19381939783b183918382738173))).map Grid.toRows)
private def box27686_29_gram1940_run32 : Option (Grid 12) := box27686_29_gram1940_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1940_run32_eq : (box27686_29_gram1940_run0.bind (run row27686Orientation.signs 16 0x21b66175b281762182a021a0b19861a59174b19381939783b183918382738173)) = box27686_29_gram1940_run32 := by decide +kernel

private theorem box27686_29_gram1940_run : box27686_29_gram1939_left.bind (run row27686Orientation.signs 48 0x21b66175b281762182a021a0b19861a59174b19381939783b18391838273817387a1a081a6219840b39891748193978391738173807376539843615287a152a1a27184a021a084909174978352738173a073807387a175a1a471a371a271a051) = box27686_29_gram1940_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x21b66175b281762182a021a0b19861a59174b19381939783b18391838273817387a1a081a6219840b39891748193978391738173807376539843615287a152a1a27184a021a084909174978352738173a073807387a175a1a471a371a271a051 box27686_29_gram1940_run0_eq (box27686_29_gram1940_run32_eq)

def box27686_29_gram1940 : Tree 12 := .close 48 0x21b66175b281762182a021a0b19861a59174b19381939783b18391838273817387a1a081a6219840b39891748193978391738173807376539843615287a152a1a27184a021a084909174978352738173a073807387a175a1a471a371a271a051
private theorem box27686_29_gram1940_checked : box27686_29_gram1940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1939_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1940_run (by decide +kernel)

private def box27686_29_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1939_right.bind (run row27686Orientation.signs 32 0x409898b6967580739753957195418621762196b8867561759174978386738573827387a185a1762184a082a021a09840849381938073765391436352615287a152a15371a271403184a021a043a787a3857352738173a073807375a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram1941_run0 : Option (Grid 12) := box27686_29_gram1941_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1941_run0_eq : (box27686_29_gram1939_right.bind (run row27686Orientation.signs 32 0x409898b6967580739753957195418621762196b8867561759174978386738573827387a185a1762184a082a021a09840849381938073765391436352615287a152a15371a271403184a021a043a787a3857352738173a073807375a154a1a471a371a271a051)) = box27686_29_gram1941_run0 := by decide +kernel

private def box27686_29_gram1941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1941_run0.bind (run row27686Orientation.signs 19 0x409898b6967580739753957195418621762196b8867561759174978386738573827387a185a1))).map Grid.toRows)
private def box27686_29_gram1941_run32 : Option (Grid 12) := box27686_29_gram1941_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1941_run32_eq : (box27686_29_gram1941_run0.bind (run row27686Orientation.signs 19 0x409898b6967580739753957195418621762196b8867561759174978386738573827387a185a1)) = box27686_29_gram1941_run32 := by decide +kernel

private theorem box27686_29_gram1941_run : box27686_29_gram1939_right.bind (run row27686Orientation.signs 51 0x409898b6967580739753957195418621762196b8867561759174978386738573827387a185a1762184a082a021a09840849381938073765391436352615287a152a15371a271403184a021a043a787a3857352738173a073807375a154a1a471a371a271a051) = box27686_29_gram1941_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409898b6967580739753957195418621762196b8867561759174978386738573827387a185a1762184a082a021a09840849381938073765391436352615287a152a15371a271403184a021a043a787a3857352738173a073807375a154a1a471a371a271a051 box27686_29_gram1941_run0_eq (box27686_29_gram1941_run32_eq)

def box27686_29_gram1941 : Tree 12 := .close 51 0x409898b6967580739753957195418621762196b8867561759174978386738573827387a185a1762184a082a021a09840849381938073765391436352615287a152a15371a271403184a021a043a787a3857352738173a073807375a154a1a471a371a271a051
private theorem box27686_29_gram1941_checked : box27686_29_gram1941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1939_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1941_run (by decide +kernel)

def box27686_29_gram1939 : Tree 12 := .split 14 0x63727653637276536372765363722130403132706371537132717031 1 10 (102453057852047) box27686_29_gram1940 box27686_29_gram1941
private theorem box27686_29_gram1939_checked : box27686_29_gram1939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1937_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1939_run box27686_29_gram1939_left_eq box27686_29_gram1939_right_eq box27686_29_gram1940_checked box27686_29_gram1941_checked

def box27686_29_gram1937 : Tree 12 := .split 13 0x984084a78493807387a1983087a380a3a07375a1a471a3714371 3 7 (97735383607242) box27686_29_gram1938 box27686_29_gram1939
private theorem box27686_29_gram1937_checked : box27686_29_gram1937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1935_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1937_run box27686_29_gram1937_left_eq box27686_29_gram1937_right_eq box27686_29_gram1938_checked box27686_29_gram1939_checked

def box27686_29_gram1935 : Tree 12 := .split 5 0xa94187a3a471a371a051 1 7 (-62419363790849) box27686_29_gram1936 box27686_29_gram1937
private theorem box27686_29_gram1935_checked : box27686_29_gram1935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1934_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1935_run box27686_29_gram1935_left_eq box27686_29_gram1935_right_eq box27686_29_gram1936_checked box27686_29_gram1937_checked

private theorem box27686_29_gram1942_run : box27686_29_gram1934_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1934_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1934_right

private def box27686_29_gram1942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1934_right 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram1942_left : Option (Grid 12) := box27686_29_gram1942_leftRows.map Grid.ofRows
private theorem box27686_29_gram1942_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1934_right 0 0 1 7 (-62419363790849) false = box27686_29_gram1942_left := by decide +kernel

private def box27686_29_gram1942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1934_right 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram1942_right : Option (Grid 12) := box27686_29_gram1942_rightRows.map Grid.ofRows
private theorem box27686_29_gram1942_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1934_right 0 0 1 7 (-62419363790849) true = box27686_29_gram1942_right := by decide +kernel

private def box27686_29_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1942_left.bind (run row27686Orientation.signs 19 0x76536372a05132708493807370514031983084a787a3807375a154a1a471a371437132717031))).map Grid.toRows)
private def box27686_29_gram1943_run0 : Option (Grid 12) := box27686_29_gram1943_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1943_run0_eq : (box27686_29_gram1942_left.bind (run row27686Orientation.signs 19 0x76536372a05132708493807370514031983084a787a3807375a154a1a471a371437132717031)) = box27686_29_gram1943_run0 := by decide +kernel

private theorem box27686_29_gram1943_run : box27686_29_gram1942_left.bind (run row27686Orientation.signs 19 0x76536372a05132708493807370514031983084a787a3807375a154a1a471a371437132717031) = box27686_29_gram1943_run0 :=
  box27686_29_gram1943_run0_eq

private def box27686_29_gram1943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1943_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1943_left : Option (Grid 12) := box27686_29_gram1943_leftRows.map Grid.ofRows
private theorem box27686_29_gram1943_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1943_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1943_left := by decide +kernel

private def box27686_29_gram1943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1943_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1943_right : Option (Grid 12) := box27686_29_gram1943_rightRows.map Grid.ofRows
private theorem box27686_29_gram1943_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1943_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1943_right := by decide +kernel

private def box27686_29_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1943_left.bind (run row27686Orientation.signs 14 0x97402130978352736372327081937653914363725371437170319840))).map Grid.toRows)
private def box27686_29_gram1944_run0 : Option (Grid 12) := box27686_29_gram1944_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1944_run0_eq : (box27686_29_gram1943_left.bind (run row27686Orientation.signs 14 0x97402130978352736372327081937653914363725371437170319840)) = box27686_29_gram1944_run0 := by decide +kernel

private theorem box27686_29_gram1944_run : box27686_29_gram1943_left.bind (run row27686Orientation.signs 14 0x97402130978352736372327081937653914363725371437170319840) = box27686_29_gram1944_run0 :=
  box27686_29_gram1944_run0_eq

private def box27686_29_gram1944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1944_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1944_left : Option (Grid 12) := box27686_29_gram1944_leftRows.map Grid.ofRows
private theorem box27686_29_gram1944_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1944_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1944_left := by decide +kernel

private def box27686_29_gram1944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1944_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1944_right : Option (Grid 12) := box27686_29_gram1944_rightRows.map Grid.ofRows
private theorem box27686_29_gram1944_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1944_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1944_right := by decide +kernel

private def box27686_29_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1944_left.bind (run row27686Orientation.signs 32 0x98b69675867595749783857387a185a1957176219840851096b88193984361529731862184a082a084909174978352738173a07380737653615287a175a154a152a1a471a271a051))).map Grid.toRows)
private def box27686_29_gram1945_run0 : Option (Grid 12) := box27686_29_gram1945_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1945_run0_eq : (box27686_29_gram1944_left.bind (run row27686Orientation.signs 32 0x98b69675867595749783857387a185a1957176219840851096b88193984361529731862184a082a084909174978352738173a07380737653615287a175a154a152a1a471a271a051)) = box27686_29_gram1945_run0 := by decide +kernel

private def box27686_29_gram1945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1945_run0.bind (run row27686Orientation.signs 4 0x98b6967586759574))).map Grid.toRows)
private def box27686_29_gram1945_run32 : Option (Grid 12) := box27686_29_gram1945_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1945_run32_eq : (box27686_29_gram1945_run0.bind (run row27686Orientation.signs 4 0x98b6967586759574)) = box27686_29_gram1945_run32 := by decide +kernel

private theorem box27686_29_gram1945_run : box27686_29_gram1944_left.bind (run row27686Orientation.signs 36 0x98b69675867595749783857387a185a1957176219840851096b88193984361529731862184a082a084909174978352738173a07380737653615287a175a154a152a1a471a271a051) = box27686_29_gram1945_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b69675867595749783857387a185a1957176219840851096b88193984361529731862184a082a084909174978352738173a07380737653615287a175a154a152a1a471a271a051 box27686_29_gram1945_run0_eq (box27686_29_gram1945_run32_eq)

def box27686_29_gram1945 : Tree 12 := .close 36 0x98b69675867595749783857387a185a1957176219840851096b88193984361529731862184a082a084909174978352738173a07380737653615287a175a154a152a1a471a271a051
private theorem box27686_29_gram1945_checked : box27686_29_gram1945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1944_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1945_run (by decide +kernel)

private def box27686_29_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1944_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b8967561759783827387a19571a05150318621762132709840974061a5849381937653954391439571537170514031a62184a082a0984043a7a0738073615287a175a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram1946_run0 : Option (Grid 12) := box27686_29_gram1946_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1946_run0_eq : (box27686_29_gram1944_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b8967561759783827387a19571a05150318621762132709840974061a5849381937653954391439571537170514031a62184a082a0984043a7a0738073615287a175a154a152a1a471a371a271a051)) = box27686_29_gram1946_run0 := by decide +kernel

private def box27686_29_gram1946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1946_run0.bind (run row27686Orientation.signs 12 0x862182a0213086b996b8967561759783827387a19571a051))).map Grid.toRows)
private def box27686_29_gram1946_run32 : Option (Grid 12) := box27686_29_gram1946_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1946_run32_eq : (box27686_29_gram1946_run0.bind (run row27686Orientation.signs 12 0x862182a0213086b996b8967561759783827387a19571a051)) = box27686_29_gram1946_run32 := by decide +kernel

private theorem box27686_29_gram1946_run : box27686_29_gram1944_right.bind (run row27686Orientation.signs 44 0x862182a0213086b996b8967561759783827387a19571a05150318621762132709840974061a5849381937653954391439571537170514031a62184a082a0984043a7a0738073615287a175a154a152a1a471a371a271a051) = box27686_29_gram1946_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862182a0213086b996b8967561759783827387a19571a05150318621762132709840974061a5849381937653954391439571537170514031a62184a082a0984043a7a0738073615287a175a154a152a1a471a371a271a051 box27686_29_gram1946_run0_eq (box27686_29_gram1946_run32_eq)

def box27686_29_gram1946 : Tree 12 := .close 44 0x862182a0213086b996b8967561759783827387a19571a05150318621762132709840974061a5849381937653954391439571537170514031a62184a082a0984043a7a0738073615287a175a154a152a1a471a371a271a051
private theorem box27686_29_gram1946_checked : box27686_29_gram1946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1944_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1946_run (by decide +kernel)

def box27686_29_gram1944 : Tree 12 := .split 14 0x97402130978352736372327081937653914363725371437170319840 1 10 (113703201419464) box27686_29_gram1945 box27686_29_gram1946
private theorem box27686_29_gram1944_checked : box27686_29_gram1944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1943_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1944_run box27686_29_gram1944_left_eq box27686_29_gram1944_right_eq box27686_29_gram1945_checked box27686_29_gram1946_checked

private def box27686_29_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1943_right.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b89675617597839843a2718621762187a084a082a0849098409740954021308073615287a152a19571a2719541503187a0327021305273a073975376539143637253714371327175317031))).map Grid.toRows)
private def box27686_29_gram1947_run0 : Option (Grid 12) := box27686_29_gram1947_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1947_run0_eq : (box27686_29_gram1943_right.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b89675617597839843a2718621762187a084a082a0849098409740954021308073615287a152a19571a2719541503187a0327021305273a073975376539143637253714371327175317031)) = box27686_29_gram1947_run0 := by decide +kernel

private def box27686_29_gram1947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1947_run0.bind (run row27686Orientation.signs 13 0x98b696758621762182a0984086b996b89675617597839843a271))).map Grid.toRows)
private def box27686_29_gram1947_run32 : Option (Grid 12) := box27686_29_gram1947_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1947_run32_eq : (box27686_29_gram1947_run0.bind (run row27686Orientation.signs 13 0x98b696758621762182a0984086b996b89675617597839843a271)) = box27686_29_gram1947_run32 := by decide +kernel

private theorem box27686_29_gram1947_run : box27686_29_gram1943_right.bind (run row27686Orientation.signs 45 0x98b696758621762182a0984086b996b89675617597839843a2718621762187a084a082a0849098409740954021308073615287a152a19571a2719541503187a0327021305273a073975376539143637253714371327175317031) = box27686_29_gram1947_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696758621762182a0984086b996b89675617597839843a2718621762187a084a082a0849098409740954021308073615287a152a19571a2719541503187a0327021305273a073975376539143637253714371327175317031 box27686_29_gram1947_run0_eq (box27686_29_gram1947_run32_eq)

def box27686_29_gram1947 : Tree 12 := .close 45 0x98b696758621762182a0984086b996b89675617597839843a2718621762187a084a082a0849098409740954021308073615287a152a19571a2719541503187a0327021305273a073975376539143637253714371327175317031
private theorem box27686_29_gram1947_checked : box27686_29_gram1947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1943_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1947_run (by decide +kernel)

def box27686_29_gram1943 : Tree 12 := .split 19 0x76536372a05132708493807370514031983084a787a3807375a154a1a471a371437132717031 3 7 (97735383607242) box27686_29_gram1944 box27686_29_gram1947
private theorem box27686_29_gram1943_checked : box27686_29_gram1943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1942_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1943_run box27686_29_gram1943_left_eq box27686_29_gram1943_right_eq box27686_29_gram1944_checked box27686_29_gram1947_checked

private def box27686_29_gram1948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1942_right.bind (run row27686Orientation.signs 8 0x9830807387a187a375a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram1948_run0 : Option (Grid 12) := box27686_29_gram1948_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1948_run0_eq : (box27686_29_gram1942_right.bind (run row27686Orientation.signs 8 0x9830807387a187a375a1a471a3717031)) = box27686_29_gram1948_run0 := by decide +kernel

private theorem box27686_29_gram1948_run : box27686_29_gram1942_right.bind (run row27686Orientation.signs 8 0x9830807387a187a375a1a471a3717031) = box27686_29_gram1948_run0 :=
  box27686_29_gram1948_run0_eq

private def box27686_29_gram1948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1948_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1948_left : Option (Grid 12) := box27686_29_gram1948_leftRows.map Grid.ofRows
private theorem box27686_29_gram1948_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1948_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1948_left := by decide +kernel

private def box27686_29_gram1948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1948_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1948_right : Option (Grid 12) := box27686_29_gram1948_rightRows.map Grid.ofRows
private theorem box27686_29_gram1948_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1948_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1948_right := by decide +kernel

private def box27686_29_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1948_left.bind (run row27686Orientation.signs 12 0x637276536372984084a0327021308493a073537143717031))).map Grid.toRows)
private def box27686_29_gram1949_run0 : Option (Grid 12) := box27686_29_gram1949_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1949_run0_eq : (box27686_29_gram1948_left.bind (run row27686Orientation.signs 12 0x637276536372984084a0327021308493a073537143717031)) = box27686_29_gram1949_run0 := by decide +kernel

private theorem box27686_29_gram1949_run : box27686_29_gram1948_left.bind (run row27686Orientation.signs 12 0x637276536372984084a0327021308493a073537143717031) = box27686_29_gram1949_run0 :=
  box27686_29_gram1949_run0_eq

private def box27686_29_gram1949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1949_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1949_left : Option (Grid 12) := box27686_29_gram1949_leftRows.map Grid.ofRows
private theorem box27686_29_gram1949_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1949_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1949_left := by decide +kernel

private def box27686_29_gram1949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1949_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1949_right : Option (Grid 12) := box27686_29_gram1949_rightRows.map Grid.ofRows
private theorem box27686_29_gram1949_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1949_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1949_right := by decide +kernel

private def box27686_29_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1949_left.bind (run row27686Orientation.signs 23 0x862184a082a0827380737653615287a181935273914363725371403121a043a7a273a073765375a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram1950_run0 : Option (Grid 12) := box27686_29_gram1950_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1950_run0_eq : (box27686_29_gram1949_left.bind (run row27686Orientation.signs 23 0x862184a082a0827380737653615287a181935273914363725371403121a043a7a273a073765375a1a471a371a051)) = box27686_29_gram1950_run0 := by decide +kernel

private theorem box27686_29_gram1950_run : box27686_29_gram1949_left.bind (run row27686Orientation.signs 23 0x862184a082a0827380737653615287a181935273914363725371403121a043a7a273a073765375a1a471a371a051) = box27686_29_gram1950_run0 :=
  box27686_29_gram1950_run0_eq

private def box27686_29_gram1950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1950_run0 0 0 1 7 (-56903990603014) false).map Grid.toRows)
private def box27686_29_gram1950_left : Option (Grid 12) := box27686_29_gram1950_leftRows.map Grid.ofRows
private theorem box27686_29_gram1950_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1950_run0 0 0 1 7 (-56903990603014) false = box27686_29_gram1950_left := by decide +kernel

private def box27686_29_gram1950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1950_run0 0 0 1 7 (-56903990603014) true).map Grid.toRows)
private def box27686_29_gram1950_right : Option (Grid 12) := box27686_29_gram1950_rightRows.map Grid.ofRows
private theorem box27686_29_gram1950_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1950_run0 0 0 1 7 (-56903990603014) true = box27686_29_gram1950_right := by decide +kernel

private def box27686_29_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1950_left.bind (run row27686Orientation.signs 32 0x98b696a5a621862198a082a021a0a94096b86175a9838673a2738273a07380739843954390436352763287a154a19571a471a371637153714371327197417031))).map Grid.toRows)
private def box27686_29_gram1951_run0 : Option (Grid 12) := box27686_29_gram1951_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1951_run0_eq : (box27686_29_gram1950_left.bind (run row27686Orientation.signs 32 0x98b696a5a621862198a082a021a0a94096b86175a9838673a2738273a07380739843954390436352763287a154a19571a471a371637153714371327197417031)) = box27686_29_gram1951_run0 := by decide +kernel

private theorem box27686_29_gram1951_run : box27686_29_gram1950_left.bind (run row27686Orientation.signs 32 0x98b696a5a621862198a082a021a0a94096b86175a9838673a2738273a07380739843954390436352763287a154a19571a471a371637153714371327197417031) = box27686_29_gram1951_run0 :=
  box27686_29_gram1951_run0_eq

def box27686_29_gram1951 : Tree 12 := .close 32 0x98b696a5a621862198a082a021a0a94096b86175a9838673a2738273a07380739843954390436352763287a154a19571a471a371637153714371327197417031
private theorem box27686_29_gram1951_checked : box27686_29_gram1951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1950_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1951_run (by decide +kernel)

private def box27686_29_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1950_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a185a1537195419731762184a021a096b843a761a58193a0738073a65398439143a072635275a154a18571a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_29_gram1952_run0 : Option (Grid 12) := box27686_29_gram1952_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1952_run0_eq : (box27686_29_gram1950_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a185a1537195419731762184a021a096b843a761a58193a0738073a65398439143a072635275a154a18571a4715471a37153714371a2717031)) = box27686_29_gram1952_run0 := by decide +kernel

private def box27686_29_gram1952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1952_run0.bind (run row27686Orientation.signs 3 0x98b696758675))).map Grid.toRows)
private def box27686_29_gram1952_run32 : Option (Grid 12) := box27686_29_gram1952_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1952_run32_eq : (box27686_29_gram1952_run0.bind (run row27686Orientation.signs 3 0x98b696758675)) = box27686_29_gram1952_run32 := by decide +kernel

private theorem box27686_29_gram1952_run : box27686_29_gram1950_right.bind (run row27686Orientation.signs 35 0x98b69675867597838573984387a185a1537195419731762184a021a096b843a761a58193a0738073a65398439143a072635275a154a18571a4715471a37153714371a2717031) = box27686_29_gram1952_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b69675867597838573984387a185a1537195419731762184a021a096b843a761a58193a0738073a65398439143a072635275a154a18571a4715471a37153714371a2717031 box27686_29_gram1952_run0_eq (box27686_29_gram1952_run32_eq)

def box27686_29_gram1952 : Tree 12 := .close 35 0x98b69675867597838573984387a185a1537195419731762184a021a096b843a761a58193a0738073a65398439143a072635275a154a18571a4715471a37153714371a2717031
private theorem box27686_29_gram1952_checked : box27686_29_gram1952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1950_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1952_run (by decide +kernel)

def box27686_29_gram1950 : Tree 12 := .split 23 0x862184a082a0827380737653615287a181935273914363725371403121a043a7a273a073765375a1a471a371a051 1 7 (-56903990603014) box27686_29_gram1951 box27686_29_gram1952
private theorem box27686_29_gram1950_checked : box27686_29_gram1950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1949_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1950_run box27686_29_gram1950_left_eq box27686_29_gram1950_right_eq box27686_29_gram1951_checked box27686_29_gram1952_checked

private def box27686_29_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1949_right.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b8967586756175984395718621762184a082a021a061a59783857382738073a6537653635287a185a18571a051973150318193527391436372537143a7a273765375a1a471a371))).map Grid.toRows)
private def box27686_29_gram1953_run0 : Option (Grid 12) := box27686_29_gram1953_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1953_run0_eq : (box27686_29_gram1949_right.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b8967586756175984395718621762184a082a021a061a59783857382738073a6537653635287a185a18571a051973150318193527391436372537143a7a273765375a1a471a371)) = box27686_29_gram1953_run0 := by decide +kernel

private def box27686_29_gram1953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1953_run0.bind (run row27686Orientation.signs 9 0x98b696758621762186b996b8967586756175))).map Grid.toRows)
private def box27686_29_gram1953_run32 : Option (Grid 12) := box27686_29_gram1953_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1953_run32_eq : (box27686_29_gram1953_run0.bind (run row27686Orientation.signs 9 0x98b696758621762186b996b8967586756175)) = box27686_29_gram1953_run32 := by decide +kernel

private theorem box27686_29_gram1953_run : box27686_29_gram1949_right.bind (run row27686Orientation.signs 41 0x98b696758621762186b996b8967586756175984395718621762184a082a021a061a59783857382738073a6537653635287a185a18571a051973150318193527391436372537143a7a273765375a1a471a371) = box27686_29_gram1953_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696758621762186b996b8967586756175984395718621762184a082a021a061a59783857382738073a6537653635287a185a18571a051973150318193527391436372537143a7a273765375a1a471a371 box27686_29_gram1953_run0_eq (box27686_29_gram1953_run32_eq)

def box27686_29_gram1953 : Tree 12 := .close 41 0x98b696758621762186b996b8967586756175984395718621762184a082a021a061a59783857382738073a6537653635287a185a18571a051973150318193527391436372537143a7a273765375a1a471a371
private theorem box27686_29_gram1953_checked : box27686_29_gram1953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1949_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1953_run (by decide +kernel)

def box27686_29_gram1949 : Tree 12 := .split 12 0x637276536372984084a0327021308493a073537143717031 1 10 (113703201419464) box27686_29_gram1950 box27686_29_gram1953
private theorem box27686_29_gram1949_checked : box27686_29_gram1949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1948_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1949_run box27686_29_gram1949_left_eq box27686_29_gram1949_right_eq box27686_29_gram1950_checked box27686_29_gram1953_checked

private def box27686_29_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1948_right.bind (run row27686Orientation.signs 16 0x63727653637284a0213084937653914363723270a07353714371327197317031))).map Grid.toRows)
private def box27686_29_gram1954_run0 : Option (Grid 12) := box27686_29_gram1954_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1954_run0_eq : (box27686_29_gram1948_right.bind (run row27686Orientation.signs 16 0x63727653637284a0213084937653914363723270a07353714371327197317031)) = box27686_29_gram1954_run0 := by decide +kernel

private theorem box27686_29_gram1954_run : box27686_29_gram1948_right.bind (run row27686Orientation.signs 16 0x63727653637284a0213084937653914363723270a07353714371327197317031) = box27686_29_gram1954_run0 :=
  box27686_29_gram1954_run0_eq

private def box27686_29_gram1954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1954_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1954_left : Option (Grid 12) := box27686_29_gram1954_leftRows.map Grid.ofRows
private theorem box27686_29_gram1954_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1954_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1954_left := by decide +kernel

private def box27686_29_gram1954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1954_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1954_right : Option (Grid 12) := box27686_29_gram1954_rightRows.map Grid.ofRows
private theorem box27686_29_gram1954_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1954_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1954_right := by decide +kernel

private def box27686_29_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1954_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762186b996b89675617597838273984387a18621762184a021a0819397537653954391436352615252a195715371a271403182a021a0984043a782735273a073807387a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram1955_run0 : Option (Grid 12) := box27686_29_gram1955_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1955_run0_eq : (box27686_29_gram1954_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762186b996b89675617597838273984387a18621762184a021a0819397537653954391436352615252a195715371a271403182a021a0984043a782735273a073807387a175a154a1a471a371a271a051)) = box27686_29_gram1955_run0 := by decide +kernel

private def box27686_29_gram1955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1955_run0.bind (run row27686Orientation.signs 12 0x98b6967595718621762186b996b896756175978382739843))).map Grid.toRows)
private def box27686_29_gram1955_run32 : Option (Grid 12) := box27686_29_gram1955_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1955_run32_eq : (box27686_29_gram1955_run0.bind (run row27686Orientation.signs 12 0x98b6967595718621762186b996b896756175978382739843)) = box27686_29_gram1955_run32 := by decide +kernel

private theorem box27686_29_gram1955_run : box27686_29_gram1954_left.bind (run row27686Orientation.signs 44 0x98b6967595718621762186b996b89675617597838273984387a18621762184a021a0819397537653954391436352615252a195715371a271403182a021a0984043a782735273a073807387a175a154a1a471a371a271a051) = box27686_29_gram1955_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967595718621762186b996b89675617597838273984387a18621762184a021a0819397537653954391436352615252a195715371a271403182a021a0984043a782735273a073807387a175a154a1a471a371a271a051 box27686_29_gram1955_run0_eq (box27686_29_gram1955_run32_eq)

def box27686_29_gram1955 : Tree 12 := .close 44 0x98b6967595718621762186b996b89675617597838273984387a18621762184a021a0819397537653954391436352615252a195715371a271403182a021a0984043a782735273a073807387a175a154a1a471a371a271a051
private theorem box27686_29_gram1955_checked : box27686_29_gram1955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1954_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1955_run (by decide +kernel)

private def box27686_29_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1954_right.bind (run row27686Orientation.signs 32 0x98b696759783984387a18621762184a082a021a086b996756175819398439571a271a05197415031762184a08493827380737653954391436352615252a1957153715431403121a043a787a35273a07375a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram1956_run0 : Option (Grid 12) := box27686_29_gram1956_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1956_run0_eq : (box27686_29_gram1954_right.bind (run row27686Orientation.signs 32 0x98b696759783984387a18621762184a082a021a086b996756175819398439571a271a05197415031762184a08493827380737653954391436352615252a1957153715431403121a043a787a35273a07375a154a1a471a371a271a051)) = box27686_29_gram1956_run0 := by decide +kernel

private def box27686_29_gram1956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1956_run0.bind (run row27686Orientation.signs 14 0x98b696759783984387a18621762184a082a021a086b9967561758193))).map Grid.toRows)
private def box27686_29_gram1956_run32 : Option (Grid 12) := box27686_29_gram1956_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1956_run32_eq : (box27686_29_gram1956_run0.bind (run row27686Orientation.signs 14 0x98b696759783984387a18621762184a082a021a086b9967561758193)) = box27686_29_gram1956_run32 := by decide +kernel

private theorem box27686_29_gram1956_run : box27686_29_gram1954_right.bind (run row27686Orientation.signs 46 0x98b696759783984387a18621762184a082a021a086b996756175819398439571a271a05197415031762184a08493827380737653954391436352615252a1957153715431403121a043a787a35273a07375a154a1a471a371a271a051) = box27686_29_gram1956_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b696759783984387a18621762184a082a021a086b996756175819398439571a271a05197415031762184a08493827380737653954391436352615252a1957153715431403121a043a787a35273a07375a154a1a471a371a271a051 box27686_29_gram1956_run0_eq (box27686_29_gram1956_run32_eq)

def box27686_29_gram1956 : Tree 12 := .close 46 0x98b696759783984387a18621762184a082a021a086b996756175819398439571a271a05197415031762184a08493827380737653954391436352615252a1957153715431403121a043a787a35273a07375a154a1a471a371a271a051
private theorem box27686_29_gram1956_checked : box27686_29_gram1956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1954_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1956_run (by decide +kernel)

def box27686_29_gram1954 : Tree 12 := .split 16 0x63727653637284a0213084937653914363723270a07353714371327197317031 1 10 (113703201419464) box27686_29_gram1955 box27686_29_gram1956
private theorem box27686_29_gram1954_checked : box27686_29_gram1954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1948_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1954_run box27686_29_gram1954_left_eq box27686_29_gram1954_right_eq box27686_29_gram1955_checked box27686_29_gram1956_checked

def box27686_29_gram1948 : Tree 12 := .split 8 0x9830807387a187a375a1a471a3717031 3 7 (97735383607242) box27686_29_gram1949 box27686_29_gram1954
private theorem box27686_29_gram1948_checked : box27686_29_gram1948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1942_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1948_run box27686_29_gram1948_left_eq box27686_29_gram1948_right_eq box27686_29_gram1949_checked box27686_29_gram1954_checked

def box27686_29_gram1942 : Tree 12 := .split 0 0x0 1 7 (-62419363790849) box27686_29_gram1943 box27686_29_gram1948
private theorem box27686_29_gram1942_checked : box27686_29_gram1942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1934_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1942_run box27686_29_gram1942_left_eq box27686_29_gram1942_right_eq box27686_29_gram1943_checked box27686_29_gram1948_checked

def box27686_29_gram1934 : Tree 12 := .split 0 0x0 1 10 (108078129635756) box27686_29_gram1935 box27686_29_gram1942
theorem box27686_29_gram1934_checked : box27686_29_gram1934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1933_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1934_run box27686_29_gram1934_left_eq box27686_29_gram1934_right_eq box27686_29_gram1935_checked box27686_29_gram1942_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
