module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.Bounds

/-! # Gram checks for row 27136 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_5_gram24_run : box27136_5_gram14_right.bind (run row27136Orientation.signs 0 0x0) = box27136_5_gram14_right :=
  run_from_zero row27136Orientation.signs 0 box27136_5_gram14_right

private def box27136_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram14_right 0 0 3 7 (160380393783412) false).map Grid.toRows)
private def box27136_5_gram24_left : Option (Grid 12) := box27136_5_gram24_leftRows.map Grid.ofRows
private theorem box27136_5_gram24_left_eq : splitChild? row27136Orientation.signs box27136_5_gram14_right 0 0 3 7 (160380393783412) false = box27136_5_gram24_left := by decide +kernel

private def box27136_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram14_right 0 0 3 7 (160380393783412) true).map Grid.toRows)
private def box27136_5_gram24_right : Option (Grid 12) := box27136_5_gram24_rightRows.map Grid.ofRows
private theorem box27136_5_gram24_right_eq : splitChild? row27136Orientation.signs box27136_5_gram14_right 0 0 3 7 (160380393783412) true = box27136_5_gram24_right := by decide +kernel

private theorem box27136_5_gram25_run : box27136_5_gram24_left.bind (run row27136Orientation.signs 0 0x0) = box27136_5_gram24_left :=
  run_from_zero row27136Orientation.signs 0 box27136_5_gram24_left

private def box27136_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram24_left 0 0 4 7 (-42190316885099) false).map Grid.toRows)
private def box27136_5_gram25_left : Option (Grid 12) := box27136_5_gram25_leftRows.map Grid.ofRows
private theorem box27136_5_gram25_left_eq : splitChild? row27136Orientation.signs box27136_5_gram24_left 0 0 4 7 (-42190316885099) false = box27136_5_gram25_left := by decide +kernel

private def box27136_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram24_left 0 0 4 7 (-42190316885099) true).map Grid.toRows)
private def box27136_5_gram25_right : Option (Grid 12) := box27136_5_gram25_rightRows.map Grid.ofRows
private theorem box27136_5_gram25_right_eq : splitChild? row27136Orientation.signs box27136_5_gram24_left 0 0 4 7 (-42190316885099) true = box27136_5_gram25_right := by decide +kernel

private def box27136_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram25_left.bind (run row27136Orientation.signs 5 0xb9a3b0a393baa094a974))).map Grid.toRows)
private def box27136_5_gram26_run0 : Option (Grid 12) := box27136_5_gram26_run0Rows.map Grid.ofRows
private theorem box27136_5_gram26_run0_eq : (box27136_5_gram25_left.bind (run row27136Orientation.signs 5 0xb9a3b0a393baa094a974)) = box27136_5_gram26_run0 := by decide +kernel

private theorem box27136_5_gram26_run : box27136_5_gram25_left.bind (run row27136Orientation.signs 5 0xb9a3b0a393baa094a974) = box27136_5_gram26_run0 :=
  box27136_5_gram26_run0_eq

private def box27136_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram26_run0 0 0 3 7 (137568341385063) false).map Grid.toRows)
private def box27136_5_gram26_left : Option (Grid 12) := box27136_5_gram26_leftRows.map Grid.ofRows
private theorem box27136_5_gram26_left_eq : splitChild? row27136Orientation.signs box27136_5_gram26_run0 0 0 3 7 (137568341385063) false = box27136_5_gram26_left := by decide +kernel

private def box27136_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram26_run0 0 0 3 7 (137568341385063) true).map Grid.toRows)
private def box27136_5_gram26_right : Option (Grid 12) := box27136_5_gram26_rightRows.map Grid.ofRows
private theorem box27136_5_gram26_right_eq : splitChild? row27136Orientation.signs box27136_5_gram26_run0 0 0 3 7 (137568341385063) true = box27136_5_gram26_right := by decide +kernel

private def box27136_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram26_left.bind (run row27136Orientation.signs 1 0x8073))).map Grid.toRows)
private def box27136_5_gram27_run0 : Option (Grid 12) := box27136_5_gram27_run0Rows.map Grid.ofRows
private theorem box27136_5_gram27_run0_eq : (box27136_5_gram26_left.bind (run row27136Orientation.signs 1 0x8073)) = box27136_5_gram27_run0 := by decide +kernel

private theorem box27136_5_gram27_run : box27136_5_gram26_left.bind (run row27136Orientation.signs 1 0x8073) = box27136_5_gram27_run0 :=
  box27136_5_gram27_run0_eq

private def box27136_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram27_run0 0 0 4 7 (-53793698208805) false).map Grid.toRows)
private def box27136_5_gram27_left : Option (Grid 12) := box27136_5_gram27_leftRows.map Grid.ofRows
private theorem box27136_5_gram27_left_eq : splitChild? row27136Orientation.signs box27136_5_gram27_run0 0 0 4 7 (-53793698208805) false = box27136_5_gram27_left := by decide +kernel

private def box27136_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram27_run0 0 0 4 7 (-53793698208805) true).map Grid.toRows)
private def box27136_5_gram27_right : Option (Grid 12) := box27136_5_gram27_rightRows.map Grid.ofRows
private theorem box27136_5_gram27_right_eq : splitChild? row27136Orientation.signs box27136_5_gram27_run0 0 0 4 7 (-53793698208805) true = box27136_5_gram27_right := by decide +kernel

private def box27136_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram27_left.bind (run row27136Orientation.signs 14 0x321021808273321021808273b9a3804393ba71a4a1947194a9748473))).map Grid.toRows)
private def box27136_5_gram28_run0 : Option (Grid 12) := box27136_5_gram28_run0Rows.map Grid.ofRows
private theorem box27136_5_gram28_run0_eq : (box27136_5_gram27_left.bind (run row27136Orientation.signs 14 0x321021808273321021808273b9a3804393ba71a4a1947194a9748473)) = box27136_5_gram28_run0 := by decide +kernel

private theorem box27136_5_gram28_run : box27136_5_gram27_left.bind (run row27136Orientation.signs 14 0x321021808273321021808273b9a3804393ba71a4a1947194a9748473) = box27136_5_gram28_run0 :=
  box27136_5_gram28_run0_eq

private def box27136_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram28_run0 0 0 3 7 (126162315185888) false).map Grid.toRows)
private def box27136_5_gram28_left : Option (Grid 12) := box27136_5_gram28_leftRows.map Grid.ofRows
private theorem box27136_5_gram28_left_eq : splitChild? row27136Orientation.signs box27136_5_gram28_run0 0 0 3 7 (126162315185888) false = box27136_5_gram28_left := by decide +kernel

private def box27136_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram28_run0 0 0 3 7 (126162315185888) true).map Grid.toRows)
private def box27136_5_gram28_right : Option (Grid 12) := box27136_5_gram28_rightRows.map Grid.ofRows
private theorem box27136_5_gram28_right_eq : splitChild? row27136Orientation.signs box27136_5_gram28_run0 0 0 3 7 (126162315185888) true = box27136_5_gram28_right := by decide +kernel

private def box27136_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram28_left.bind (run row27136Orientation.signs 7 0x9781974191b8b1a5a17481737143))).map Grid.toRows)
private def box27136_5_gram29_run0 : Option (Grid 12) := box27136_5_gram29_run0Rows.map Grid.ofRows
private theorem box27136_5_gram29_run0_eq : (box27136_5_gram28_left.bind (run row27136Orientation.signs 7 0x9781974191b8b1a5a17481737143)) = box27136_5_gram29_run0 := by decide +kernel

private theorem box27136_5_gram29_run : box27136_5_gram28_left.bind (run row27136Orientation.signs 7 0x9781974191b8b1a5a17481737143) = box27136_5_gram29_run0 :=
  box27136_5_gram29_run0_eq

def box27136_5_gram29 : Tree 12 := .close 7 0x9781974191b8b1a5a17481737143
private theorem box27136_5_gram29_checked : box27136_5_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram29_run (by decide +kernel)

private def box27136_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram28_right.bind (run row27136Orientation.signs 32 0x976292ba76a9b2a992a7a697b296a2749274a6b3a2b36372764242313240213032ba63a942a7a6976497b296a2b376926472324092a742a7b2966394a2b36472324092a742a7b296a2b3a672321092a7b296a2b3927121803210b296804392718271218071408473827380737043))).map Grid.toRows)
private def box27136_5_gram30_run0 : Option (Grid 12) := box27136_5_gram30_run0Rows.map Grid.ofRows
private theorem box27136_5_gram30_run0_eq : (box27136_5_gram28_right.bind (run row27136Orientation.signs 32 0x976292ba76a9b2a992a7a697b296a2749274a6b3a2b36372764242313240213032ba63a942a7a6976497b296a2b376926472324092a742a7b2966394a2b36472324092a742a7b296a2b3a672321092a7b296a2b3927121803210b296804392718271218071408473827380737043)) = box27136_5_gram30_run0 := by decide +kernel

private def box27136_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram30_run0.bind (run row27136Orientation.signs 23 0x976292ba76a9b2a992a7a697b296a2749274a6b3a2b36372764242313240213032ba63a942a7a6976497b296a2b3))).map Grid.toRows)
private def box27136_5_gram30_run32 : Option (Grid 12) := box27136_5_gram30_run32Rows.map Grid.ofRows
private theorem box27136_5_gram30_run32_eq : (box27136_5_gram30_run0.bind (run row27136Orientation.signs 23 0x976292ba76a9b2a992a7a697b296a2749274a6b3a2b36372764242313240213032ba63a942a7a6976497b296a2b3)) = box27136_5_gram30_run32 := by decide +kernel

private theorem box27136_5_gram30_run : box27136_5_gram28_right.bind (run row27136Orientation.signs 55 0x976292ba76a9b2a992a7a697b296a2749274a6b3a2b36372764242313240213032ba63a942a7a6976497b296a2b376926472324092a742a7b2966394a2b36472324092a742a7b296a2b3a672321092a7b296a2b3927121803210b296804392718271218071408473827380737043) = box27136_5_gram30_run32 :=
  run_from_eq row27136Orientation.signs 32 23 0x976292ba76a9b2a992a7a697b296a2749274a6b3a2b36372764242313240213032ba63a942a7a6976497b296a2b376926472324092a742a7b2966394a2b36472324092a742a7b296a2b3a672321092a7b296a2b3927121803210b296804392718271218071408473827380737043 box27136_5_gram30_run0_eq (box27136_5_gram30_run32_eq)

def box27136_5_gram30 : Tree 12 := .close 55 0x976292ba76a9b2a992a7a697b296a2749274a6b3a2b36372764242313240213032ba63a942a7a6976497b296a2b376926472324092a742a7b2966394a2b36472324092a742a7b296a2b3a672321092a7b296a2b3927121803210b296804392718271218071408473827380737043
private theorem box27136_5_gram30_checked : box27136_5_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram30_run (by decide +kernel)

def box27136_5_gram28 : Tree 12 := .split 14 0x321021808273321021808273b9a3804393ba71a4a1947194a9748473 3 7 (126162315185888) box27136_5_gram29 box27136_5_gram30
private theorem box27136_5_gram28_checked : box27136_5_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram28_run box27136_5_gram28_left_eq box27136_5_gram28_right_eq box27136_5_gram29_checked box27136_5_gram30_checked

private def box27136_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram27_right.bind (run row27136Orientation.signs 19 0xa043a3b9a9749374a074ba53a07297817041a29071407130b39871a4a194a094937490747043))).map Grid.toRows)
private def box27136_5_gram31_run0 : Option (Grid 12) := box27136_5_gram31_run0Rows.map Grid.ofRows
private theorem box27136_5_gram31_run0_eq : (box27136_5_gram27_right.bind (run row27136Orientation.signs 19 0xa043a3b9a9749374a074ba53a07297817041a29071407130b39871a4a194a094937490747043)) = box27136_5_gram31_run0 := by decide +kernel

private theorem box27136_5_gram31_run : box27136_5_gram27_right.bind (run row27136Orientation.signs 19 0xa043a3b9a9749374a074ba53a07297817041a29071407130b39871a4a194a094937490747043) = box27136_5_gram31_run0 :=
  box27136_5_gram31_run0_eq

def box27136_5_gram31 : Tree 12 := .close 19 0xa043a3b9a9749374a074ba53a07297817041a29071407130b39871a4a194a094937490747043
private theorem box27136_5_gram31_checked : box27136_5_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram31_run (by decide +kernel)

def box27136_5_gram27 : Tree 12 := .split 1 0x8073 4 7 (-53793698208805) box27136_5_gram28 box27136_5_gram31
private theorem box27136_5_gram27_checked : box27136_5_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram27_run box27136_5_gram27_left_eq box27136_5_gram27_right_eq box27136_5_gram28_checked box27136_5_gram31_checked

private def box27136_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram26_right.bind (run row27136Orientation.signs 11 0x21808273321021808043607271308473827380737043))).map Grid.toRows)
private def box27136_5_gram32_run0 : Option (Grid 12) := box27136_5_gram32_run0Rows.map Grid.ofRows
private theorem box27136_5_gram32_run0_eq : (box27136_5_gram26_right.bind (run row27136Orientation.signs 11 0x21808273321021808043607271308473827380737043)) = box27136_5_gram32_run0 := by decide +kernel

private theorem box27136_5_gram32_run : box27136_5_gram26_right.bind (run row27136Orientation.signs 11 0x21808273321021808043607271308473827380737043) = box27136_5_gram32_run0 :=
  box27136_5_gram32_run0_eq

private def box27136_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram32_run0 0 0 4 7 (-53793698208805) false).map Grid.toRows)
private def box27136_5_gram32_left : Option (Grid 12) := box27136_5_gram32_leftRows.map Grid.ofRows
private theorem box27136_5_gram32_left_eq : splitChild? row27136Orientation.signs box27136_5_gram32_run0 0 0 4 7 (-53793698208805) false = box27136_5_gram32_left := by decide +kernel

private def box27136_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram32_run0 0 0 4 7 (-53793698208805) true).map Grid.toRows)
private def box27136_5_gram32_right : Option (Grid 12) := box27136_5_gram32_rightRows.map Grid.ofRows
private theorem box27136_5_gram32_right_eq : splitChild? row27136Orientation.signs box27136_5_gram32_run0 0 0 4 7 (-53793698208805) true = box27136_5_gram32_right := by decide +kernel

private def box27136_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram32_left.bind (run row27136Orientation.signs 32 0xa962a69092ba92a7a697b296a274a6b3a2b3a6729062423132402130632032ba92a742a7b2966394a2b3b9a360b292712190b0a96497b2969276a974a074b9a390437692607297819271218032707140a094a974937491748273714370433210))).map Grid.toRows)
private def box27136_5_gram33_run0 : Option (Grid 12) := box27136_5_gram33_run0Rows.map Grid.ofRows
private theorem box27136_5_gram33_run0_eq : (box27136_5_gram32_left.bind (run row27136Orientation.signs 32 0xa962a69092ba92a7a697b296a274a6b3a2b3a6729062423132402130632032ba92a742a7b2966394a2b3b9a360b292712190b0a96497b2969276a974a074b9a390437692607297819271218032707140a094a974937491748273714370433210)) = box27136_5_gram33_run0 := by decide +kernel

private def box27136_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram33_run0.bind (run row27136Orientation.signs 16 0xa962a69092ba92a7a697b296a274a6b3a2b3a6729062423132402130632032ba))).map Grid.toRows)
private def box27136_5_gram33_run32 : Option (Grid 12) := box27136_5_gram33_run32Rows.map Grid.ofRows
private theorem box27136_5_gram33_run32_eq : (box27136_5_gram33_run0.bind (run row27136Orientation.signs 16 0xa962a69092ba92a7a697b296a274a6b3a2b3a6729062423132402130632032ba)) = box27136_5_gram33_run32 := by decide +kernel

private theorem box27136_5_gram33_run : box27136_5_gram32_left.bind (run row27136Orientation.signs 48 0xa962a69092ba92a7a697b296a274a6b3a2b3a6729062423132402130632032ba92a742a7b2966394a2b3b9a360b292712190b0a96497b2969276a974a074b9a390437692607297819271218032707140a094a974937491748273714370433210) = box27136_5_gram33_run32 :=
  run_from_eq row27136Orientation.signs 32 16 0xa962a69092ba92a7a697b296a274a6b3a2b3a6729062423132402130632032ba92a742a7b2966394a2b3b9a360b292712190b0a96497b2969276a974a074b9a390437692607297819271218032707140a094a974937491748273714370433210 box27136_5_gram33_run0_eq (box27136_5_gram33_run32_eq)

def box27136_5_gram33 : Tree 12 := .close 48 0xa962a69092ba92a7a697b296a274a6b3a2b3a6729062423132402130632032ba92a742a7b2966394a2b3b9a360b292712190b0a96497b2969276a974a074b9a390437692607297819271218032707140a094a974937491748273714370433210
private theorem box27136_5_gram33_checked : box27136_5_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram33_run (by decide +kernel)

private def box27136_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram32_right.bind (run row27136Orientation.signs 5 0xb9a393bab9a3a194a974))).map Grid.toRows)
private def box27136_5_gram34_run0 : Option (Grid 12) := box27136_5_gram34_run0Rows.map Grid.ofRows
private theorem box27136_5_gram34_run0_eq : (box27136_5_gram32_right.bind (run row27136Orientation.signs 5 0xb9a393bab9a3a194a974)) = box27136_5_gram34_run0 := by decide +kernel

private theorem box27136_5_gram34_run : box27136_5_gram32_right.bind (run row27136Orientation.signs 5 0xb9a393bab9a3a194a974) = box27136_5_gram34_run0 :=
  box27136_5_gram34_run0_eq

private def box27136_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram34_run0 0 0 3 7 (148974367584237) false).map Grid.toRows)
private def box27136_5_gram34_left : Option (Grid 12) := box27136_5_gram34_leftRows.map Grid.ofRows
private theorem box27136_5_gram34_left_eq : splitChild? row27136Orientation.signs box27136_5_gram34_run0 0 0 3 7 (148974367584237) false = box27136_5_gram34_left := by decide +kernel

private def box27136_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram34_run0 0 0 3 7 (148974367584237) true).map Grid.toRows)
private def box27136_5_gram34_right : Option (Grid 12) := box27136_5_gram34_rightRows.map Grid.ofRows
private theorem box27136_5_gram34_right_eq : splitChild? row27136Orientation.signs box27136_5_gram34_run0 0 0 3 7 (148974367584237) true = box27136_5_gram34_right := by decide +kernel

private def box27136_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram34_left.bind (run row27136Orientation.signs 32 0x6497b2968273928132bab2968273928132bab2968273928132ba42a7b296a2b38273928132bab29682737692928132bab2968273928132bab2968273928132bab2968273928132bab296827392813210827321803210804321808473827380733210))).map Grid.toRows)
private def box27136_5_gram35_run0 : Option (Grid 12) := box27136_5_gram35_run0Rows.map Grid.ofRows
private theorem box27136_5_gram35_run0_eq : (box27136_5_gram34_left.bind (run row27136Orientation.signs 32 0x6497b2968273928132bab2968273928132bab2968273928132ba42a7b296a2b38273928132bab29682737692928132bab2968273928132bab2968273928132bab2968273928132bab296827392813210827321803210804321808473827380733210)) = box27136_5_gram35_run0 := by decide +kernel

private def box27136_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram35_run0.bind (run row27136Orientation.signs 17 0x6497b2968273928132bab2968273928132bab2968273928132ba42a7b296a2b38273))).map Grid.toRows)
private def box27136_5_gram35_run32 : Option (Grid 12) := box27136_5_gram35_run32Rows.map Grid.ofRows
private theorem box27136_5_gram35_run32_eq : (box27136_5_gram35_run0.bind (run row27136Orientation.signs 17 0x6497b2968273928132bab2968273928132bab2968273928132ba42a7b296a2b38273)) = box27136_5_gram35_run32 := by decide +kernel

private theorem box27136_5_gram35_run : box27136_5_gram34_left.bind (run row27136Orientation.signs 49 0x6497b2968273928132bab2968273928132bab2968273928132ba42a7b296a2b38273928132bab29682737692928132bab2968273928132bab2968273928132bab2968273928132bab296827392813210827321803210804321808473827380733210) = box27136_5_gram35_run32 :=
  run_from_eq row27136Orientation.signs 32 17 0x6497b2968273928132bab2968273928132bab2968273928132ba42a7b296a2b38273928132bab29682737692928132bab2968273928132bab2968273928132bab2968273928132bab296827392813210827321803210804321808473827380733210 box27136_5_gram35_run0_eq (box27136_5_gram35_run32_eq)

private def box27136_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram35_run32 0 0 4 7 (-47992007546952) false).map Grid.toRows)
private def box27136_5_gram35_left : Option (Grid 12) := box27136_5_gram35_leftRows.map Grid.ofRows
private theorem box27136_5_gram35_left_eq : splitChild? row27136Orientation.signs box27136_5_gram35_run32 0 0 4 7 (-47992007546952) false = box27136_5_gram35_left := by decide +kernel

private def box27136_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram35_run32 0 0 4 7 (-47992007546952) true).map Grid.toRows)
private def box27136_5_gram35_right : Option (Grid 12) := box27136_5_gram35_rightRows.map Grid.ofRows
private theorem box27136_5_gram35_right_eq : splitChild? row27136Orientation.signs box27136_5_gram35_run32 0 0 4 7 (-47992007546952) true = box27136_5_gram35_right := by decide +kernel

private def box27136_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram35_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b390627642978192818271423163a02130632032ba63a942a7a6976497b2966094a9749174a074a6b3a2b3b9a3904360b276926472637260729781a0413240714093bab0a992a742a7a6976497b296927671a46394a974a17491749074a2b3714370437692647292817140))).map Grid.toRows)
private def box27136_5_gram36_run0 : Option (Grid 12) := box27136_5_gram36_run0Rows.map Grid.ofRows
private theorem box27136_5_gram36_run0_eq : (box27136_5_gram35_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b390627642978192818271423163a02130632032ba63a942a7a6976497b2966094a9749174a074a6b3a2b3b9a3904360b276926472637260729781a0413240714093bab0a992a742a7a6976497b296927671a46394a974a17491749074a2b3714370437692647292817140)) = box27136_5_gram36_run0 := by decide +kernel

private def box27136_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram36_run0.bind (run row27136Orientation.signs 26 0x706276a960a9a697a6b390627642978192818271423163a02130632032ba63a942a7a6976497b2966094a9749174a074a6b3a2b3))).map Grid.toRows)
private def box27136_5_gram36_run32 : Option (Grid 12) := box27136_5_gram36_run32Rows.map Grid.ofRows
private theorem box27136_5_gram36_run32_eq : (box27136_5_gram36_run0.bind (run row27136Orientation.signs 26 0x706276a960a9a697a6b390627642978192818271423163a02130632032ba63a942a7a6976497b2966094a9749174a074a6b3a2b3)) = box27136_5_gram36_run32 := by decide +kernel

private theorem box27136_5_gram36_run : box27136_5_gram35_left.bind (run row27136Orientation.signs 58 0x706276a960a9a697a6b390627642978192818271423163a02130632032ba63a942a7a6976497b2966094a9749174a074a6b3a2b3b9a3904360b276926472637260729781a0413240714093bab0a992a742a7a6976497b296927671a46394a974a17491749074a2b3714370437692647292817140) = box27136_5_gram36_run32 :=
  run_from_eq row27136Orientation.signs 32 26 0x706276a960a9a697a6b390627642978192818271423163a02130632032ba63a942a7a6976497b2966094a9749174a074a6b3a2b3b9a3904360b276926472637260729781a0413240714093bab0a992a742a7a6976497b296927671a46394a974a17491749074a2b3714370437692647292817140 box27136_5_gram36_run0_eq (box27136_5_gram36_run32_eq)

def box27136_5_gram36 : Tree 12 := .close 58 0x706276a960a9a697a6b390627642978192818271423163a02130632032ba63a942a7a6976497b2966094a9749174a074a6b3a2b3b9a3904360b276926472637260729781a0413240714093bab0a992a742a7a6976497b296927671a46394a974a17491749074a2b3714370437692647292817140
private theorem box27136_5_gram36_checked : box27136_5_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram36_run (by decide +kernel)

private def box27136_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram35_right.bind (run row27136Orientation.signs 32 0x642042ba60a9b49842a7a6976497a2974297b2969276a9749074a6b3a2b38473769297819281847182712180a697927671a463949174807371437043647263727140))).map Grid.toRows)
private def box27136_5_gram37_run0 : Option (Grid 12) := box27136_5_gram37_run0Rows.map Grid.ofRows
private theorem box27136_5_gram37_run0_eq : (box27136_5_gram35_right.bind (run row27136Orientation.signs 32 0x642042ba60a9b49842a7a6976497a2974297b2969276a9749074a6b3a2b38473769297819281847182712180a697927671a463949174807371437043647263727140)) = box27136_5_gram37_run0 := by decide +kernel

private def box27136_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram37_run0.bind (run row27136Orientation.signs 1 0x6420))).map Grid.toRows)
private def box27136_5_gram37_run32 : Option (Grid 12) := box27136_5_gram37_run32Rows.map Grid.ofRows
private theorem box27136_5_gram37_run32_eq : (box27136_5_gram37_run0.bind (run row27136Orientation.signs 1 0x6420)) = box27136_5_gram37_run32 := by decide +kernel

private theorem box27136_5_gram37_run : box27136_5_gram35_right.bind (run row27136Orientation.signs 33 0x642042ba60a9b49842a7a6976497a2974297b2969276a9749074a6b3a2b38473769297819281847182712180a697927671a463949174807371437043647263727140) = box27136_5_gram37_run32 :=
  run_from_eq row27136Orientation.signs 32 1 0x642042ba60a9b49842a7a6976497a2974297b2969276a9749074a6b3a2b38473769297819281847182712180a697927671a463949174807371437043647263727140 box27136_5_gram37_run0_eq (box27136_5_gram37_run32_eq)

def box27136_5_gram37 : Tree 12 := .close 33 0x642042ba60a9b49842a7a6976497a2974297b2969276a9749074a6b3a2b38473769297819281847182712180a697927671a463949174807371437043647263727140
private theorem box27136_5_gram37_checked : box27136_5_gram37.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram37_run (by decide +kernel)

def box27136_5_gram35 : Tree 12 := .split 49 0x6497b2968273928132bab2968273928132bab2968273928132ba42a7b296a2b38273928132bab29682737692928132bab2968273928132bab2968273928132bab2968273928132bab296827392813210827321803210804321808473827380733210 4 7 (-47992007546952) box27136_5_gram36 box27136_5_gram37
private theorem box27136_5_gram35_checked : box27136_5_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram35_run box27136_5_gram35_left_eq box27136_5_gram35_right_eq box27136_5_gram36_checked box27136_5_gram37_checked

private def box27136_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram34_right.bind (run row27136Orientation.signs 24 0x9762928182719721213032baa297b2969276a97481437692978192818271218032707140843084738273807371437043))).map Grid.toRows)
private def box27136_5_gram38_run0 : Option (Grid 12) := box27136_5_gram38_run0Rows.map Grid.ofRows
private theorem box27136_5_gram38_run0_eq : (box27136_5_gram34_right.bind (run row27136Orientation.signs 24 0x9762928182719721213032baa297b2969276a97481437692978192818271218032707140843084738273807371437043)) = box27136_5_gram38_run0 := by decide +kernel

private theorem box27136_5_gram38_run : box27136_5_gram34_right.bind (run row27136Orientation.signs 24 0x9762928182719721213032baa297b2969276a97481437692978192818271218032707140843084738273807371437043) = box27136_5_gram38_run0 :=
  box27136_5_gram38_run0_eq

def box27136_5_gram38 : Tree 12 := .close 24 0x9762928182719721213032baa297b2969276a97481437692978192818271218032707140843084738273807371437043
private theorem box27136_5_gram38_checked : box27136_5_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram38_run (by decide +kernel)

def box27136_5_gram34 : Tree 12 := .split 5 0xb9a393bab9a3a194a974 3 7 (148974367584237) box27136_5_gram35 box27136_5_gram38
private theorem box27136_5_gram34_checked : box27136_5_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram34_run box27136_5_gram34_left_eq box27136_5_gram34_right_eq box27136_5_gram35_checked box27136_5_gram38_checked

def box27136_5_gram32 : Tree 12 := .split 11 0x21808273321021808043607271308473827380737043 4 7 (-53793698208805) box27136_5_gram33 box27136_5_gram34
private theorem box27136_5_gram32_checked : box27136_5_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram32_run box27136_5_gram32_left_eq box27136_5_gram32_right_eq box27136_5_gram33_checked box27136_5_gram34_checked

def box27136_5_gram26 : Tree 12 := .split 5 0xb9a3b0a393baa094a974 3 7 (137568341385063) box27136_5_gram27 box27136_5_gram32
private theorem box27136_5_gram26_checked : box27136_5_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram26_run box27136_5_gram26_left_eq box27136_5_gram26_right_eq box27136_5_gram27_checked box27136_5_gram32_checked

private def box27136_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram25_right.bind (run row27136Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27136_5_gram39_run0 : Option (Grid 12) := box27136_5_gram39_run0Rows.map Grid.ofRows
private theorem box27136_5_gram39_run0_eq : (box27136_5_gram25_right.bind (run row27136Orientation.signs 1 0xa974)) = box27136_5_gram39_run0 := by decide +kernel

private theorem box27136_5_gram39_run : box27136_5_gram25_right.bind (run row27136Orientation.signs 1 0xa974) = box27136_5_gram39_run0 :=
  box27136_5_gram39_run0_eq

private def box27136_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram39_run0 0 0 3 7 (137568341385063) false).map Grid.toRows)
private def box27136_5_gram39_left : Option (Grid 12) := box27136_5_gram39_leftRows.map Grid.ofRows
private theorem box27136_5_gram39_left_eq : splitChild? row27136Orientation.signs box27136_5_gram39_run0 0 0 3 7 (137568341385063) false = box27136_5_gram39_left := by decide +kernel

private def box27136_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram39_run0 0 0 3 7 (137568341385063) true).map Grid.toRows)
private def box27136_5_gram39_right : Option (Grid 12) := box27136_5_gram39_rightRows.map Grid.ofRows
private theorem box27136_5_gram39_right_eq : splitChild? row27136Orientation.signs box27136_5_gram39_run0 0 0 3 7 (137568341385063) true = box27136_5_gram39_right := by decide +kernel

private def box27136_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram39_left.bind (run row27136Orientation.signs 32 0x40324231324021404230321042ba32bab498b296b9a3ba53928142318490218093409140b3988094a2b3b9a38273ba53906292813280218093403210b398b29692766074b9a382737692906282919281932132802180321064979276607482737692829192813280218032108273814380432180321084738273827121808470327093749174907482738073714370437130))).map Grid.toRows)
private def box27136_5_gram40_run0 : Option (Grid 12) := box27136_5_gram40_run0Rows.map Grid.ofRows
private theorem box27136_5_gram40_run0_eq : (box27136_5_gram39_left.bind (run row27136Orientation.signs 32 0x40324231324021404230321042ba32bab498b296b9a3ba53928142318490218093409140b3988094a2b3b9a38273ba53906292813280218093403210b398b29692766074b9a382737692906282919281932132802180321064979276607482737692829192813280218032108273814380432180321084738273827121808470327093749174907482738073714370437130)) = box27136_5_gram40_run0 := by decide +kernel

private def box27136_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram40_run0.bind (run row27136Orientation.signs 32 0x40324231324021404230321042ba32bab498b296b9a3ba53928142318490218093409140b3988094a2b3b9a38273ba53906292813280218093403210b398b29692766074b9a3827376929062829192819321))).map Grid.toRows)
private def box27136_5_gram40_run32 : Option (Grid 12) := box27136_5_gram40_run32Rows.map Grid.ofRows
private theorem box27136_5_gram40_run32_eq : (box27136_5_gram40_run0.bind (run row27136Orientation.signs 32 0x40324231324021404230321042ba32bab498b296b9a3ba53928142318490218093409140b3988094a2b3b9a38273ba53906292813280218093403210b398b29692766074b9a3827376929062829192819321)) = box27136_5_gram40_run32 := by decide +kernel

private def box27136_5_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram40_run32.bind (run row27136Orientation.signs 9 0x40324231324021404230321042ba32bab498))).map Grid.toRows)
private def box27136_5_gram40_run64 : Option (Grid 12) := box27136_5_gram40_run64Rows.map Grid.ofRows
private theorem box27136_5_gram40_run64_eq : (box27136_5_gram40_run32.bind (run row27136Orientation.signs 9 0x40324231324021404230321042ba32bab498)) = box27136_5_gram40_run64 := by decide +kernel

private theorem box27136_5_gram40_run : box27136_5_gram39_left.bind (run row27136Orientation.signs 73 0x40324231324021404230321042ba32bab498b296b9a3ba53928142318490218093409140b3988094a2b3b9a38273ba53906292813280218093403210b398b29692766074b9a382737692906282919281932132802180321064979276607482737692829192813280218032108273814380432180321084738273827121808470327093749174907482738073714370437130) = box27136_5_gram40_run64 :=
  run_from_eq row27136Orientation.signs 32 41 0x40324231324021404230321042ba32bab498b296b9a3ba53928142318490218093409140b3988094a2b3b9a38273ba53906292813280218093403210b398b29692766074b9a382737692906282919281932132802180321064979276607482737692829192813280218032108273814380432180321084738273827121808470327093749174907482738073714370437130 box27136_5_gram40_run0_eq (run_from_eq row27136Orientation.signs 32 9 0x40324231324021404230321042ba32bab498b296b9a3ba53928142318490218093409140b3988094a2b3b9a38273ba53906292813280218093403210b398b29692766074b9a3827376929062829192819321 box27136_5_gram40_run32_eq (box27136_5_gram40_run64_eq))

def box27136_5_gram40 : Tree 12 := .close 73 0x40324231324021404230321042ba32bab498b296b9a3ba53928142318490218093409140b3988094a2b3b9a38273ba53906292813280218093403210b398b29692766074b9a382737692906282919281932132802180321064979276607482737692829192813280218032108273814380432180321084738273827121808470327093749174907482738073714370437130
private theorem box27136_5_gram40_checked : box27136_5_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram40_run (by decide +kernel)

private def box27136_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram39_right.bind (run row27136Orientation.signs 14 0x21808273321021808273321021808273321080432180847382738073))).map Grid.toRows)
private def box27136_5_gram41_run0 : Option (Grid 12) := box27136_5_gram41_run0Rows.map Grid.ofRows
private theorem box27136_5_gram41_run0_eq : (box27136_5_gram39_right.bind (run row27136Orientation.signs 14 0x21808273321021808273321021808273321080432180847382738073)) = box27136_5_gram41_run0 := by decide +kernel

private theorem box27136_5_gram41_run : box27136_5_gram39_right.bind (run row27136Orientation.signs 14 0x21808273321021808273321021808273321080432180847382738073) = box27136_5_gram41_run0 :=
  box27136_5_gram41_run0_eq

private def box27136_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram41_run0 0 0 4 7 (-30586935561393) false).map Grid.toRows)
private def box27136_5_gram41_left : Option (Grid 12) := box27136_5_gram41_leftRows.map Grid.ofRows
private theorem box27136_5_gram41_left_eq : splitChild? row27136Orientation.signs box27136_5_gram41_run0 0 0 4 7 (-30586935561393) false = box27136_5_gram41_left := by decide +kernel

private def box27136_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram41_run0 0 0 4 7 (-30586935561393) true).map Grid.toRows)
private def box27136_5_gram41_right : Option (Grid 12) := box27136_5_gram41_rightRows.map Grid.ofRows
private theorem box27136_5_gram41_right_eq : splitChild? row27136Orientation.signs box27136_5_gram41_run0 0 0 4 7 (-30586935561393) true = box27136_5_gram41_right := by decide +kernel

private def box27136_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram41_left.bind (run row27136Orientation.signs 11 0x321093bab9a3218080436072713093baa97484737043))).map Grid.toRows)
private def box27136_5_gram42_run0 : Option (Grid 12) := box27136_5_gram42_run0Rows.map Grid.ofRows
private theorem box27136_5_gram42_run0_eq : (box27136_5_gram41_left.bind (run row27136Orientation.signs 11 0x321093bab9a3218080436072713093baa97484737043)) = box27136_5_gram42_run0 := by decide +kernel

private theorem box27136_5_gram42_run : box27136_5_gram41_left.bind (run row27136Orientation.signs 11 0x321093bab9a3218080436072713093baa97484737043) = box27136_5_gram42_run0 :=
  box27136_5_gram42_run0_eq

private def box27136_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram42_run0 0 0 3 7 (148974367584237) false).map Grid.toRows)
private def box27136_5_gram42_left : Option (Grid 12) := box27136_5_gram42_leftRows.map Grid.ofRows
private theorem box27136_5_gram42_left_eq : splitChild? row27136Orientation.signs box27136_5_gram42_run0 0 0 3 7 (148974367584237) false = box27136_5_gram42_left := by decide +kernel

private def box27136_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram42_run0 0 0 3 7 (148974367584237) true).map Grid.toRows)
private def box27136_5_gram42_right : Option (Grid 12) := box27136_5_gram42_rightRows.map Grid.ofRows
private theorem box27136_5_gram42_right_eq : splitChild? row27136Orientation.signs box27136_5_gram42_run0 0 0 3 7 (148974367584237) true = box27136_5_gram42_right := by decide +kernel

private def box27136_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram42_left.bind (run row27136Orientation.signs 32 0x42a7a2974297927676a4a694a974a6b3a2b3ba53a3b263b27692649264727642978192818271423121306320321032ba60a9a9b8b398a6976497b2969276a8749374917490746074b9a38473ba53814390437692a072a2918291978192818271a0412180843093bab398a1979374917484738273807371437043))).map Grid.toRows)
private def box27136_5_gram43_run0 : Option (Grid 12) := box27136_5_gram43_run0Rows.map Grid.ofRows
private theorem box27136_5_gram43_run0_eq : (box27136_5_gram42_left.bind (run row27136Orientation.signs 32 0x42a7a2974297927676a4a694a974a6b3a2b3ba53a3b263b27692649264727642978192818271423121306320321032ba60a9a9b8b398a6976497b2969276a8749374917490746074b9a38473ba53814390437692a072a2918291978192818271a0412180843093bab398a1979374917484738273807371437043)) = box27136_5_gram43_run0 := by decide +kernel

private def box27136_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram43_run0.bind (run row27136Orientation.signs 29 0x42a7a2974297927676a4a694a974a6b3a2b3ba53a3b263b27692649264727642978192818271423121306320321032ba60a9a9b8b398a6976497))).map Grid.toRows)
private def box27136_5_gram43_run32 : Option (Grid 12) := box27136_5_gram43_run32Rows.map Grid.ofRows
private theorem box27136_5_gram43_run32_eq : (box27136_5_gram43_run0.bind (run row27136Orientation.signs 29 0x42a7a2974297927676a4a694a974a6b3a2b3ba53a3b263b27692649264727642978192818271423121306320321032ba60a9a9b8b398a6976497)) = box27136_5_gram43_run32 := by decide +kernel

private theorem box27136_5_gram43_run : box27136_5_gram42_left.bind (run row27136Orientation.signs 61 0x42a7a2974297927676a4a694a974a6b3a2b3ba53a3b263b27692649264727642978192818271423121306320321032ba60a9a9b8b398a6976497b2969276a8749374917490746074b9a38473ba53814390437692a072a2918291978192818271a0412180843093bab398a1979374917484738273807371437043) = box27136_5_gram43_run32 :=
  run_from_eq row27136Orientation.signs 32 29 0x42a7a2974297927676a4a694a974a6b3a2b3ba53a3b263b27692649264727642978192818271423121306320321032ba60a9a9b8b398a6976497b2969276a8749374917490746074b9a38473ba53814390437692a072a2918291978192818271a0412180843093bab398a1979374917484738273807371437043 box27136_5_gram43_run0_eq (box27136_5_gram43_run32_eq)

def box27136_5_gram43 : Tree 12 := .close 61 0x42a7a2974297927676a4a694a974a6b3a2b3ba53a3b263b27692649264727642978192818271423121306320321032ba60a9a9b8b398a6976497b2969276a8749374917490746074b9a38473ba53814390437692a072a2918291978192818271a0412180843093bab398a1979374917484738273807371437043
private theorem box27136_5_gram43_checked : box27136_5_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram43_run (by decide +kernel)

private def box27136_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram42_right.bind (run row27136Orientation.signs 32 0x209692767694609490747692649264726072976290627642703292814281827142319721849091407140213032106497328770946074769290628291928182712130321032876074829121303210649732879276769282919281827121809276804376926072928182712180714084738273807371437043))).map Grid.toRows)
private def box27136_5_gram44_run0 : Option (Grid 12) := box27136_5_gram44_run0Rows.map Grid.ofRows
private theorem box27136_5_gram44_run0_eq : (box27136_5_gram42_right.bind (run row27136Orientation.signs 32 0x209692767694609490747692649264726072976290627642703292814281827142319721849091407140213032106497328770946074769290628291928182712130321032876074829121303210649732879276769282919281827121809276804376926072928182712180714084738273807371437043)) = box27136_5_gram44_run0 := by decide +kernel

private def box27136_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram44_run0.bind (run row27136Orientation.signs 28 0x2096927676946094907476926492647260729762906276427032928142818271423197218490914071402130321064973287709460747692))).map Grid.toRows)
private def box27136_5_gram44_run32 : Option (Grid 12) := box27136_5_gram44_run32Rows.map Grid.ofRows
private theorem box27136_5_gram44_run32_eq : (box27136_5_gram44_run0.bind (run row27136Orientation.signs 28 0x2096927676946094907476926492647260729762906276427032928142818271423197218490914071402130321064973287709460747692)) = box27136_5_gram44_run32 := by decide +kernel

private theorem box27136_5_gram44_run : box27136_5_gram42_right.bind (run row27136Orientation.signs 60 0x209692767694609490747692649264726072976290627642703292814281827142319721849091407140213032106497328770946074769290628291928182712130321032876074829121303210649732879276769282919281827121809276804376926072928182712180714084738273807371437043) = box27136_5_gram44_run32 :=
  run_from_eq row27136Orientation.signs 32 28 0x209692767694609490747692649264726072976290627642703292814281827142319721849091407140213032106497328770946074769290628291928182712130321032876074829121303210649732879276769282919281827121809276804376926072928182712180714084738273807371437043 box27136_5_gram44_run0_eq (box27136_5_gram44_run32_eq)

def box27136_5_gram44 : Tree 12 := .close 60 0x209692767694609490747692649264726072976290627642703292814281827142319721849091407140213032106497328770946074769290628291928182712130321032876074829121303210649732879276769282919281827121809276804376926072928182712180714084738273807371437043
private theorem box27136_5_gram44_checked : box27136_5_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram44_run (by decide +kernel)

def box27136_5_gram42 : Tree 12 := .split 11 0x321093bab9a3218080436072713093baa97484737043 3 7 (148974367584237) box27136_5_gram43 box27136_5_gram44
private theorem box27136_5_gram42_checked : box27136_5_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram42_run box27136_5_gram42_left_eq box27136_5_gram42_right_eq box27136_5_gram43_checked box27136_5_gram44_checked

private def box27136_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram41_right.bind (run row27136Orientation.signs 32 0x74624231213032106497328776946472764282914231213032106497328792767692647282919281423121303210328792768273769282919281213032103287927682737692829192812180328792768273769282919281321092769174714376929281218071308273807370433210))).map Grid.toRows)
private def box27136_5_gram45_run0 : Option (Grid 12) := box27136_5_gram45_run0Rows.map Grid.ofRows
private theorem box27136_5_gram45_run0_eq : (box27136_5_gram41_right.bind (run row27136Orientation.signs 32 0x74624231213032106497328776946472764282914231213032106497328792767692647282919281423121303210328792768273769282919281213032103287927682737692829192812180328792768273769282919281321092769174714376929281218071308273807370433210)) = box27136_5_gram45_run0 := by decide +kernel

private def box27136_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram45_run0.bind (run row27136Orientation.signs 24 0x746242312130321064973287769464727642829142312130321064973287927676926472829192814231213032103287))).map Grid.toRows)
private def box27136_5_gram45_run32 : Option (Grid 12) := box27136_5_gram45_run32Rows.map Grid.ofRows
private theorem box27136_5_gram45_run32_eq : (box27136_5_gram45_run0.bind (run row27136Orientation.signs 24 0x746242312130321064973287769464727642829142312130321064973287927676926472829192814231213032103287)) = box27136_5_gram45_run32 := by decide +kernel

private theorem box27136_5_gram45_run : box27136_5_gram41_right.bind (run row27136Orientation.signs 56 0x74624231213032106497328776946472764282914231213032106497328792767692647282919281423121303210328792768273769282919281213032103287927682737692829192812180328792768273769282919281321092769174714376929281218071308273807370433210) = box27136_5_gram45_run32 :=
  run_from_eq row27136Orientation.signs 32 24 0x74624231213032106497328776946472764282914231213032106497328792767692647282919281423121303210328792768273769282919281213032103287927682737692829192812180328792768273769282919281321092769174714376929281218071308273807370433210 box27136_5_gram45_run0_eq (box27136_5_gram45_run32_eq)

def box27136_5_gram45 : Tree 12 := .close 56 0x74624231213032106497328776946472764282914231213032106497328792767692647282919281423121303210328792768273769282919281213032103287927682737692829192812180328792768273769282919281321092769174714376929281218071308273807370433210
private theorem box27136_5_gram45_checked : box27136_5_gram45.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram45_run (by decide +kernel)

def box27136_5_gram41 : Tree 12 := .split 14 0x21808273321021808273321021808273321080432180847382738073 4 7 (-30586935561393) box27136_5_gram42 box27136_5_gram45
private theorem box27136_5_gram41_checked : box27136_5_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram41_run box27136_5_gram41_left_eq box27136_5_gram41_right_eq box27136_5_gram42_checked box27136_5_gram45_checked

def box27136_5_gram39 : Tree 12 := .split 1 0xa974 3 7 (137568341385063) box27136_5_gram40 box27136_5_gram41
private theorem box27136_5_gram39_checked : box27136_5_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram39_run box27136_5_gram39_left_eq box27136_5_gram39_right_eq box27136_5_gram40_checked box27136_5_gram41_checked

def box27136_5_gram25 : Tree 12 := .split 0 0x0 4 7 (-42190316885099) box27136_5_gram26 box27136_5_gram39
private theorem box27136_5_gram25_checked : box27136_5_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram25_run box27136_5_gram25_left_eq box27136_5_gram25_right_eq box27136_5_gram26_checked box27136_5_gram39_checked

private def box27136_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram24_right.bind (run row27136Orientation.signs 10 0x8273213032108043607271302130328784737043))).map Grid.toRows)
private def box27136_5_gram46_run0 : Option (Grid 12) := box27136_5_gram46_run0Rows.map Grid.ofRows
private theorem box27136_5_gram46_run0_eq : (box27136_5_gram24_right.bind (run row27136Orientation.signs 10 0x8273213032108043607271302130328784737043)) = box27136_5_gram46_run0 := by decide +kernel

private theorem box27136_5_gram46_run : box27136_5_gram24_right.bind (run row27136Orientation.signs 10 0x8273213032108043607271302130328784737043) = box27136_5_gram46_run0 :=
  box27136_5_gram46_run0_eq

private def box27136_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram46_run0 0 0 4 7 (-42190316885099) false).map Grid.toRows)
private def box27136_5_gram46_left : Option (Grid 12) := box27136_5_gram46_leftRows.map Grid.ofRows
private theorem box27136_5_gram46_left_eq : splitChild? row27136Orientation.signs box27136_5_gram46_run0 0 0 4 7 (-42190316885099) false = box27136_5_gram46_left := by decide +kernel

private def box27136_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram46_run0 0 0 4 7 (-42190316885099) true).map Grid.toRows)
private def box27136_5_gram46_right : Option (Grid 12) := box27136_5_gram46_rightRows.map Grid.ofRows
private theorem box27136_5_gram46_right_eq : splitChild? row27136Orientation.signs box27136_5_gram46_run0 0 0 4 7 (-42190316885099) true = box27136_5_gram46_right := by decide +kernel

private def box27136_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram46_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_5_gram47_run0 : Option (Grid 12) := box27136_5_gram47_run0Rows.map Grid.ofRows
private theorem box27136_5_gram47_run0_eq : (box27136_5_gram46_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_5_gram47_run0 := by decide +kernel

private theorem box27136_5_gram47_run : box27136_5_gram46_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_5_gram47_run0 :=
  box27136_5_gram47_run0_eq

def box27136_5_gram47 : Tree 12 := .close 1 0x7043
private theorem box27136_5_gram47_checked : box27136_5_gram47.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram47_run (by decide +kernel)

private def box27136_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram46_right.bind (run row27136Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27136_5_gram48_run0 : Option (Grid 12) := box27136_5_gram48_run0Rows.map Grid.ofRows
private theorem box27136_5_gram48_run0_eq : (box27136_5_gram46_right.bind (run row27136Orientation.signs 1 0x7140)) = box27136_5_gram48_run0 := by decide +kernel

private theorem box27136_5_gram48_run : box27136_5_gram46_right.bind (run row27136Orientation.signs 1 0x7140) = box27136_5_gram48_run0 :=
  box27136_5_gram48_run0_eq

private def box27136_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram48_run0 0 0 3 7 (183192446181761) false).map Grid.toRows)
private def box27136_5_gram48_left : Option (Grid 12) := box27136_5_gram48_leftRows.map Grid.ofRows
private theorem box27136_5_gram48_left_eq : splitChild? row27136Orientation.signs box27136_5_gram48_run0 0 0 3 7 (183192446181761) false = box27136_5_gram48_left := by decide +kernel

private def box27136_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram48_run0 0 0 3 7 (183192446181761) true).map Grid.toRows)
private def box27136_5_gram48_right : Option (Grid 12) := box27136_5_gram48_rightRows.map Grid.ofRows
private theorem box27136_5_gram48_right_eq : splitChild? row27136Orientation.signs box27136_5_gram48_run0 0 0 3 7 (183192446181761) true = box27136_5_gram48_right := by decide +kernel

private def box27136_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram48_left.bind (run row27136Orientation.signs 32 0x8032329192818271824180414231849093409140713021307320931032103287709490628291928182712130321032879276607476928291928182712180649792768043769297819281827121809276847380737143769292718271))).map Grid.toRows)
private def box27136_5_gram49_run0 : Option (Grid 12) := box27136_5_gram49_run0Rows.map Grid.ofRows
private theorem box27136_5_gram49_run0_eq : (box27136_5_gram48_left.bind (run row27136Orientation.signs 32 0x8032329192818271824180414231849093409140713021307320931032103287709490628291928182712130321032879276607476928291928182712180649792768043769297819281827121809276847380737143769292718271)) = box27136_5_gram49_run0 := by decide +kernel

private def box27136_5_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram49_run0.bind (run row27136Orientation.signs 14 0x80323291928182718241804142318490934091407130213073209310))).map Grid.toRows)
private def box27136_5_gram49_run32 : Option (Grid 12) := box27136_5_gram49_run32Rows.map Grid.ofRows
private theorem box27136_5_gram49_run32_eq : (box27136_5_gram49_run0.bind (run row27136Orientation.signs 14 0x80323291928182718241804142318490934091407130213073209310)) = box27136_5_gram49_run32 := by decide +kernel

private theorem box27136_5_gram49_run : box27136_5_gram48_left.bind (run row27136Orientation.signs 46 0x8032329192818271824180414231849093409140713021307320931032103287709490628291928182712130321032879276607476928291928182712180649792768043769297819281827121809276847380737143769292718271) = box27136_5_gram49_run32 :=
  run_from_eq row27136Orientation.signs 32 14 0x8032329192818271824180414231849093409140713021307320931032103287709490628291928182712130321032879276607476928291928182712180649792768043769297819281827121809276847380737143769292718271 box27136_5_gram49_run0_eq (box27136_5_gram49_run32_eq)

def box27136_5_gram49 : Tree 12 := .close 46 0x8032329192818271824180414231849093409140713021307320931032103287709490628291928182712130321032879276607476928291928182712180649792768043769297819281827121809276847380737143769292718271
private theorem box27136_5_gram49_checked : box27136_5_gram49.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram48_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram49_run (by decide +kernel)

private def box27136_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram48_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_5_gram50_run0 : Option (Grid 12) := box27136_5_gram50_run0Rows.map Grid.ofRows
private theorem box27136_5_gram50_run0_eq : (box27136_5_gram48_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_5_gram50_run0 := by decide +kernel

private theorem box27136_5_gram50_run : box27136_5_gram48_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_5_gram50_run0 :=
  box27136_5_gram50_run0_eq

def box27136_5_gram50 : Tree 12 := .close 1 0x7043
private theorem box27136_5_gram50_checked : box27136_5_gram50.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram48_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram50_run (by decide +kernel)

def box27136_5_gram48 : Tree 12 := .split 1 0x7140 3 7 (183192446181761) box27136_5_gram49 box27136_5_gram50
private theorem box27136_5_gram48_checked : box27136_5_gram48.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram46_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram48_run box27136_5_gram48_left_eq box27136_5_gram48_right_eq box27136_5_gram49_checked box27136_5_gram50_checked

def box27136_5_gram46 : Tree 12 := .split 10 0x8273213032108043607271302130328784737043 4 7 (-42190316885099) box27136_5_gram47 box27136_5_gram48
private theorem box27136_5_gram46_checked : box27136_5_gram46.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram46_run box27136_5_gram46_left_eq box27136_5_gram46_right_eq box27136_5_gram47_checked box27136_5_gram48_checked

def box27136_5_gram24 : Tree 12 := .split 0 0x0 3 7 (160380393783412) box27136_5_gram25 box27136_5_gram46
theorem box27136_5_gram24_checked : box27136_5_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram24_run box27136_5_gram24_left_eq box27136_5_gram24_right_eq box27136_5_gram25_checked box27136_5_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
