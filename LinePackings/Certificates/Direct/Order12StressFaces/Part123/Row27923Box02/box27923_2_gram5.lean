module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box02.Bounds

/-! # Gram checks for row 27923 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram4_left.bind (run row27923Orientation.signs 2 0x73b8b753))).map Grid.toRows)
private def box27923_2_gram5_run0 : Option (Grid 12) := box27923_2_gram5_run0Rows.map Grid.ofRows
private theorem box27923_2_gram5_run0_eq : (box27923_2_gram4_left.bind (run row27923Orientation.signs 2 0x73b8b753)) = box27923_2_gram5_run0 := by decide +kernel

private theorem box27923_2_gram5_run : box27923_2_gram4_left.bind (run row27923Orientation.signs 2 0x73b8b753) = box27923_2_gram5_run0 :=
  box27923_2_gram5_run0_eq

private def box27923_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram5_run0 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27923_2_gram5_left : Option (Grid 12) := box27923_2_gram5_leftRows.map Grid.ofRows
private theorem box27923_2_gram5_left_eq : splitChild? row27923Orientation.signs box27923_2_gram5_run0 0 0 1 7 (-63039195157743) false = box27923_2_gram5_left := by decide +kernel

private def box27923_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram5_run0 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27923_2_gram5_right : Option (Grid 12) := box27923_2_gram5_rightRows.map Grid.ofRows
private theorem box27923_2_gram5_right_eq : splitChild? row27923Orientation.signs box27923_2_gram5_run0 0 0 1 7 (-63039195157743) true = box27923_2_gram5_right := by decide +kernel

private theorem box27923_2_gram6_run : box27923_2_gram5_left.bind (run row27923Orientation.signs 0 0x0) = box27923_2_gram5_left :=
  run_from_zero row27923Orientation.signs 0 box27923_2_gram5_left

private def box27923_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram5_left 0 0 3 7 (74683431918551) false).map Grid.toRows)
private def box27923_2_gram6_left : Option (Grid 12) := box27923_2_gram6_leftRows.map Grid.ofRows
private theorem box27923_2_gram6_left_eq : splitChild? row27923Orientation.signs box27923_2_gram5_left 0 0 3 7 (74683431918551) false = box27923_2_gram6_left := by decide +kernel

private def box27923_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram5_left 0 0 3 7 (74683431918551) true).map Grid.toRows)
private def box27923_2_gram6_right : Option (Grid 12) := box27923_2_gram6_rightRows.map Grid.ofRows
private theorem box27923_2_gram6_right_eq : splitChild? row27923Orientation.signs box27923_2_gram5_left 0 0 3 7 (74683431918551) true = box27923_2_gram6_right := by decide +kernel

private def box27923_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram6_left.bind (run row27923Orientation.signs 9 0xb051b031503153b7b097b175b783b7537031))).map Grid.toRows)
private def box27923_2_gram7_run0 : Option (Grid 12) := box27923_2_gram7_run0Rows.map Grid.ofRows
private theorem box27923_2_gram7_run0_eq : (box27923_2_gram6_left.bind (run row27923Orientation.signs 9 0xb051b031503153b7b097b175b783b7537031)) = box27923_2_gram7_run0 := by decide +kernel

private theorem box27923_2_gram7_run : box27923_2_gram6_left.bind (run row27923Orientation.signs 9 0xb051b031503153b7b097b175b783b7537031) = box27923_2_gram7_run0 :=
  box27923_2_gram7_run0_eq

def box27923_2_gram7 : Tree 12 := .close 9 0xb051b031503153b7b097b175b783b7537031
private theorem box27923_2_gram7_checked : box27923_2_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram7_run (by decide +kernel)

private def box27923_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram6_right.bind (run row27923Orientation.signs 3 0x9283b9738273))).map Grid.toRows)
private def box27923_2_gram8_run0 : Option (Grid 12) := box27923_2_gram8_run0Rows.map Grid.ofRows
private theorem box27923_2_gram8_run0_eq : (box27923_2_gram6_right.bind (run row27923Orientation.signs 3 0x9283b9738273)) = box27923_2_gram8_run0 := by decide +kernel

private theorem box27923_2_gram8_run : box27923_2_gram6_right.bind (run row27923Orientation.signs 3 0x9283b9738273) = box27923_2_gram8_run0 :=
  box27923_2_gram8_run0_eq

private def box27923_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram8_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27923_2_gram8_left : Option (Grid 12) := box27923_2_gram8_leftRows.map Grid.ofRows
private theorem box27923_2_gram8_left_eq : splitChild? row27923Orientation.signs box27923_2_gram8_run0 0 0 1 7 (-86682027774671) false = box27923_2_gram8_left := by decide +kernel

private def box27923_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram8_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27923_2_gram8_right : Option (Grid 12) := box27923_2_gram8_rightRows.map Grid.ofRows
private theorem box27923_2_gram8_right_eq : splitChild? row27923Orientation.signs box27923_2_gram8_run0 0 0 1 7 (-86682027774671) true = box27923_2_gram8_right := by decide +kernel

private def box27923_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram8_left.bind (run row27923Orientation.signs 11 0x5321213032102130321095b885412130547182713271))).map Grid.toRows)
private def box27923_2_gram9_run0 : Option (Grid 12) := box27923_2_gram9_run0Rows.map Grid.ofRows
private theorem box27923_2_gram9_run0_eq : (box27923_2_gram8_left.bind (run row27923Orientation.signs 11 0x5321213032102130321095b885412130547182713271)) = box27923_2_gram9_run0 := by decide +kernel

private theorem box27923_2_gram9_run : box27923_2_gram8_left.bind (run row27923Orientation.signs 11 0x5321213032102130321095b885412130547182713271) = box27923_2_gram9_run0 :=
  box27923_2_gram9_run0_eq

private def box27923_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram9_run0 0 0 3 7 (93687193013338) false).map Grid.toRows)
private def box27923_2_gram9_left : Option (Grid 12) := box27923_2_gram9_leftRows.map Grid.ofRows
private theorem box27923_2_gram9_left_eq : splitChild? row27923Orientation.signs box27923_2_gram9_run0 0 0 3 7 (93687193013338) false = box27923_2_gram9_left := by decide +kernel

private def box27923_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram9_run0 0 0 3 7 (93687193013338) true).map Grid.toRows)
private def box27923_2_gram9_right : Option (Grid 12) := box27923_2_gram9_rightRows.map Grid.ofRows
private theorem box27923_2_gram9_right_eq : splitChild? row27923Orientation.signs box27923_2_gram9_run0 0 0 3 7 (93687193013338) true = box27923_2_gram9_right := by decide +kernel

private def box27923_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram9_left.bind (run row27923Orientation.signs 32 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b973b273b753b15232b1b231532121303210b783b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b783b973b398b7839783b973b073b7537031))).map Grid.toRows)
private def box27923_2_gram10_run0 : Option (Grid 12) := box27923_2_gram10_run0Rows.map Grid.ofRows
private theorem box27923_2_gram10_run0_eq : (box27923_2_gram9_left.bind (run row27923Orientation.signs 32 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b973b273b753b15232b1b231532121303210b783b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b783b973b398b7839783b973b073b7537031)) = box27923_2_gram10_run0 := by decide +kernel

private def box27923_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram10_run0.bind (run row27923Orientation.signs 32 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b973))).map Grid.toRows)
private def box27923_2_gram10_run32 : Option (Grid 12) := box27923_2_gram10_run32Rows.map Grid.ofRows
private theorem box27923_2_gram10_run32_eq : (box27923_2_gram10_run0.bind (run row27923Orientation.signs 32 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b973)) = box27923_2_gram10_run32 := by decide +kernel

private def box27923_2_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram10_run32.bind (run row27923Orientation.signs 32 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273))).map Grid.toRows)
private def box27923_2_gram10_run64 : Option (Grid 12) := box27923_2_gram10_run64Rows.map Grid.ofRows
private theorem box27923_2_gram10_run64_eq : (box27923_2_gram10_run32.bind (run row27923Orientation.signs 32 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273)) = box27923_2_gram10_run64 := by decide +kernel

private def box27923_2_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram10_run64.bind (run row27923Orientation.signs 17 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210))).map Grid.toRows)
private def box27923_2_gram10_run96 : Option (Grid 12) := box27923_2_gram10_run96Rows.map Grid.ofRows
private theorem box27923_2_gram10_run96_eq : (box27923_2_gram10_run64.bind (run row27923Orientation.signs 17 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210)) = box27923_2_gram10_run96 := by decide +kernel

private theorem box27923_2_gram10_run : box27923_2_gram9_left.bind (run row27923Orientation.signs 113 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b973b273b753b15232b1b231532121303210b783b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b783b973b398b7839783b973b073b7537031) = box27923_2_gram10_run96 :=
  run_from_eq row27923Orientation.signs 32 81 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b973b273b753b15232b1b231532121303210b783b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b783b973b398b7839783b973b073b7537031 box27923_2_gram10_run0_eq (run_from_eq row27923Orientation.signs 32 49 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b973 box27923_2_gram10_run32_eq (run_from_eq row27923Orientation.signs 32 17 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273 box27923_2_gram10_run64_eq (box27923_2_gram10_run96_eq)))

private def box27923_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram10_run96 0 0 1 7 (-98503444083135) false).map Grid.toRows)
private def box27923_2_gram10_left : Option (Grid 12) := box27923_2_gram10_leftRows.map Grid.ofRows
private theorem box27923_2_gram10_left_eq : splitChild? row27923Orientation.signs box27923_2_gram10_run96 0 0 1 7 (-98503444083135) false = box27923_2_gram10_left := by decide +kernel

private def box27923_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram10_run96 0 0 1 7 (-98503444083135) true).map Grid.toRows)
private def box27923_2_gram10_right : Option (Grid 12) := box27923_2_gram10_rightRows.map Grid.ofRows
private theorem box27923_2_gram10_right_eq : splitChild? row27923Orientation.signs box27923_2_gram10_run96 0 0 1 7 (-98503444083135) true = box27923_2_gram10_right := by decide +kernel

private def box27923_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram10_left.bind (run row27923Orientation.signs 32 0x906596a465b364b39573907363b260b29652635232b170b150b1b4819471b27192715271b0517051b231b031b32153215021965043502130321095b843b891b850976095b475b17565b38193b783b28395738573927391739073b75365b291726352b15270325471827152713271b231703153215021213063203210))).map Grid.toRows)
private def box27923_2_gram11_run0 : Option (Grid 12) := box27923_2_gram11_run0Rows.map Grid.ofRows
private theorem box27923_2_gram11_run0_eq : (box27923_2_gram10_left.bind (run row27923Orientation.signs 32 0x906596a465b364b39573907363b260b29652635232b170b150b1b4819471b27192715271b0517051b231b031b32153215021965043502130321095b843b891b850976095b475b17565b38193b783b28395738573927391739073b75365b291726352b15270325471827152713271b231703153215021213063203210)) = box27923_2_gram11_run0 := by decide +kernel

private def box27923_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram11_run0.bind (run row27923Orientation.signs 30 0x906596a465b364b39573907363b260b29652635232b170b150b1b4819471b27192715271b0517051b231b031b32153215021965043502130321095b8))).map Grid.toRows)
private def box27923_2_gram11_run32 : Option (Grid 12) := box27923_2_gram11_run32Rows.map Grid.ofRows
private theorem box27923_2_gram11_run32_eq : (box27923_2_gram11_run0.bind (run row27923Orientation.signs 30 0x906596a465b364b39573907363b260b29652635232b170b150b1b4819471b27192715271b0517051b231b031b32153215021965043502130321095b8)) = box27923_2_gram11_run32 := by decide +kernel

private theorem box27923_2_gram11_run : box27923_2_gram10_left.bind (run row27923Orientation.signs 62 0x906596a465b364b39573907363b260b29652635232b170b150b1b4819471b27192715271b0517051b231b031b32153215021965043502130321095b843b891b850976095b475b17565b38193b783b28395738573927391739073b75365b291726352b15270325471827152713271b231703153215021213063203210) = box27923_2_gram11_run32 :=
  run_from_eq row27923Orientation.signs 32 30 0x906596a465b364b39573907363b260b29652635232b170b150b1b4819471b27192715271b0517051b231b031b32153215021965043502130321095b843b891b850976095b475b17565b38193b783b28395738573927391739073b75365b291726352b15270325471827152713271b231703153215021213063203210 box27923_2_gram11_run0_eq (box27923_2_gram11_run32_eq)

def box27923_2_gram11 : Tree 12 := .close 62 0x906596a465b364b39573907363b260b29652635232b170b150b1b4819471b27192715271b0517051b231b031b32153215021965043502130321095b843b891b850976095b475b17565b38193b783b28395738573927391739073b75365b291726352b15270325471827152713271b231703153215021213063203210
private theorem box27923_2_gram11_checked : box27923_2_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram11_run (by decide +kernel)

private def box27923_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram10_right.bind (run row27923Orientation.signs 32 0x926596a465b364b39652635294719271527153419650213043b891b895b7b3876095b47565b38193957391739073b75365b260b2635232b15471b37153714371b2715271b731b2317031435063203210))).map Grid.toRows)
private def box27923_2_gram12_run0 : Option (Grid 12) := box27923_2_gram12_run0Rows.map Grid.ofRows
private theorem box27923_2_gram12_run0_eq : (box27923_2_gram10_right.bind (run row27923Orientation.signs 32 0x926596a465b364b39652635294719271527153419650213043b891b895b7b3876095b47565b38193957391739073b75365b260b2635232b15471b37153714371b2715271b731b2317031435063203210)) = box27923_2_gram12_run0 := by decide +kernel

private def box27923_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram12_run0.bind (run row27923Orientation.signs 8 0x926596a465b364b39652635294719271))).map Grid.toRows)
private def box27923_2_gram12_run32 : Option (Grid 12) := box27923_2_gram12_run32Rows.map Grid.ofRows
private theorem box27923_2_gram12_run32_eq : (box27923_2_gram12_run0.bind (run row27923Orientation.signs 8 0x926596a465b364b39652635294719271)) = box27923_2_gram12_run32 := by decide +kernel

private theorem box27923_2_gram12_run : box27923_2_gram10_right.bind (run row27923Orientation.signs 40 0x926596a465b364b39652635294719271527153419650213043b891b895b7b3876095b47565b38193957391739073b75365b260b2635232b15471b37153714371b2715271b731b2317031435063203210) = box27923_2_gram12_run32 :=
  run_from_eq row27923Orientation.signs 32 8 0x926596a465b364b39652635294719271527153419650213043b891b895b7b3876095b47565b38193957391739073b75365b260b2635232b15471b37153714371b2715271b731b2317031435063203210 box27923_2_gram12_run0_eq (box27923_2_gram12_run32_eq)

def box27923_2_gram12 : Tree 12 := .close 40 0x926596a465b364b39652635294719271527153419650213043b891b895b7b3876095b47565b38193957391739073b75365b260b2635232b15471b37153714371b2715271b731b2317031435063203210
private theorem box27923_2_gram12_checked : box27923_2_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram12_run (by decide +kernel)

def box27923_2_gram10 : Tree 12 := .split 113 0x95b891b8b398b175b783b97385739273b75360b232b1b051b2315321502121303210b398b175b783b973b273b753b152605232b150b1b231b031532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b973b273b753b15232b1b231532121303210b783b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b783b973b398b7839783b973b073b7537031 1 7 (-98503444083135) box27923_2_gram11 box27923_2_gram12
private theorem box27923_2_gram10_checked : box27923_2_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram10_run box27923_2_gram10_left_eq box27923_2_gram10_right_eq box27923_2_gram11_checked box27923_2_gram12_checked

private def box27923_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram9_right.bind (run row27923Orientation.signs 32 0x926596a465b364b39283827396526352b48153219650b4759475b17565b392839573b75365b2b2815271532150214350213063203210b253635260525271532121303210b175b7839783217390735043437132717031))).map Grid.toRows)
private def box27923_2_gram13_run0 : Option (Grid 12) := box27923_2_gram13_run0Rows.map Grid.ofRows
private theorem box27923_2_gram13_run0_eq : (box27923_2_gram9_right.bind (run row27923Orientation.signs 32 0x926596a465b364b39283827396526352b48153219650b4759475b17565b392839573b75365b2b2815271532150214350213063203210b253635260525271532121303210b175b7839783217390735043437132717031)) = box27923_2_gram13_run0 := by decide +kernel

private def box27923_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram13_run0.bind (run row27923Orientation.signs 11 0x926596a465b364b39283827396526352b48153219650))).map Grid.toRows)
private def box27923_2_gram13_run32 : Option (Grid 12) := box27923_2_gram13_run32Rows.map Grid.ofRows
private theorem box27923_2_gram13_run32_eq : (box27923_2_gram13_run0.bind (run row27923Orientation.signs 11 0x926596a465b364b39283827396526352b48153219650)) = box27923_2_gram13_run32 := by decide +kernel

private theorem box27923_2_gram13_run : box27923_2_gram9_right.bind (run row27923Orientation.signs 43 0x926596a465b364b39283827396526352b48153219650b4759475b17565b392839573b75365b2b2815271532150214350213063203210b253635260525271532121303210b175b7839783217390735043437132717031) = box27923_2_gram13_run32 :=
  run_from_eq row27923Orientation.signs 32 11 0x926596a465b364b39283827396526352b48153219650b4759475b17565b392839573b75365b2b2815271532150214350213063203210b253635260525271532121303210b175b7839783217390735043437132717031 box27923_2_gram13_run0_eq (box27923_2_gram13_run32_eq)

def box27923_2_gram13 : Tree 12 := .close 43 0x926596a465b364b39283827396526352b48153219650b4759475b17565b392839573b75365b2b2815271532150214350213063203210b253635260525271532121303210b175b7839783217390735043437132717031
private theorem box27923_2_gram13_checked : box27923_2_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram13_run (by decide +kernel)

def box27923_2_gram9 : Tree 12 := .split 11 0x5321213032102130321095b885412130547182713271 3 7 (93687193013338) box27923_2_gram10 box27923_2_gram13
private theorem box27923_2_gram9_checked : box27923_2_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram9_run box27923_2_gram9_left_eq box27923_2_gram9_right_eq box27923_2_gram10_checked box27923_2_gram13_checked

private def box27923_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram8_right.bind (run row27923Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27923_2_gram14_run0 : Option (Grid 12) := box27923_2_gram14_run0Rows.map Grid.ofRows
private theorem box27923_2_gram14_run0_eq : (box27923_2_gram8_right.bind (run row27923Orientation.signs 2 0x85415471)) = box27923_2_gram14_run0 := by decide +kernel

private theorem box27923_2_gram14_run : box27923_2_gram8_right.bind (run row27923Orientation.signs 2 0x85415471) = box27923_2_gram14_run0 :=
  box27923_2_gram14_run0_eq

private def box27923_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram14_run0 0 0 3 7 (93687193013338) false).map Grid.toRows)
private def box27923_2_gram14_left : Option (Grid 12) := box27923_2_gram14_leftRows.map Grid.ofRows
private theorem box27923_2_gram14_left_eq : splitChild? row27923Orientation.signs box27923_2_gram14_run0 0 0 3 7 (93687193013338) false = box27923_2_gram14_left := by decide +kernel

private def box27923_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram14_run0 0 0 3 7 (93687193013338) true).map Grid.toRows)
private def box27923_2_gram14_right : Option (Grid 12) := box27923_2_gram14_rightRows.map Grid.ofRows
private theorem box27923_2_gram14_right_eq : splitChild? row27923Orientation.signs box27923_2_gram14_run0 0 0 3 7 (93687193013338) true = box27923_2_gram14_right := by decide +kernel

private def box27923_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram14_left.bind (run row27923Orientation.signs 29 0x218091b7b475b17580b4b7838273b0313210b398b475b175b783b973b1732180b398b97382739173b3874375b7839783b0738073b75353717031))).map Grid.toRows)
private def box27923_2_gram15_run0 : Option (Grid 12) := box27923_2_gram15_run0Rows.map Grid.ofRows
private theorem box27923_2_gram15_run0_eq : (box27923_2_gram14_left.bind (run row27923Orientation.signs 29 0x218091b7b475b17580b4b7838273b0313210b398b475b175b783b973b1732180b398b97382739173b3874375b7839783b0738073b75353717031)) = box27923_2_gram15_run0 := by decide +kernel

private theorem box27923_2_gram15_run : box27923_2_gram14_left.bind (run row27923Orientation.signs 29 0x218091b7b475b17580b4b7838273b0313210b398b475b175b783b973b1732180b398b97382739173b3874375b7839783b0738073b75353717031) = box27923_2_gram15_run0 :=
  box27923_2_gram15_run0_eq

private def box27923_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram15_run0 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27923_2_gram15_left : Option (Grid 12) := box27923_2_gram15_leftRows.map Grid.ofRows
private theorem box27923_2_gram15_left_eq : splitChild? row27923Orientation.signs box27923_2_gram15_run0 0 0 1 7 (-74860611466207) false = box27923_2_gram15_left := by decide +kernel

private def box27923_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram15_run0 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27923_2_gram15_right : Option (Grid 12) := box27923_2_gram15_rightRows.map Grid.ofRows
private theorem box27923_2_gram15_right_eq : splitChild? row27923Orientation.signs box27923_2_gram15_run0 0 0 1 7 (-74860611466207) true = box27923_2_gram15_right := by decide +kernel

private def box27923_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram15_left.bind (run row27923Orientation.signs 32 0xb2a6a295ba84a574a2749573b2739273b7534253ba43a891a791a3918471b3714371927132715341b43121803270a8b995b873b891b7b475b175a19481738073b753ba43947154715371437182717031))).map Grid.toRows)
private def box27923_2_gram16_run0 : Option (Grid 12) := box27923_2_gram16_run0Rows.map Grid.ofRows
private theorem box27923_2_gram16_run0_eq : (box27923_2_gram15_left.bind (run row27923Orientation.signs 32 0xb2a6a295ba84a574a2749573b2739273b7534253ba43a891a791a3918471b3714371927132715341b43121803270a8b995b873b891b7b475b175a19481738073b753ba43947154715371437182717031)) = box27923_2_gram16_run0 := by decide +kernel

private def box27923_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram16_run0.bind (run row27923Orientation.signs 8 0xb2a6a295ba84a574a2749573b2739273))).map Grid.toRows)
private def box27923_2_gram16_run32 : Option (Grid 12) := box27923_2_gram16_run32Rows.map Grid.ofRows
private theorem box27923_2_gram16_run32_eq : (box27923_2_gram16_run0.bind (run row27923Orientation.signs 8 0xb2a6a295ba84a574a2749573b2739273)) = box27923_2_gram16_run32 := by decide +kernel

private theorem box27923_2_gram16_run : box27923_2_gram15_left.bind (run row27923Orientation.signs 40 0xb2a6a295ba84a574a2749573b2739273b7534253ba43a891a791a3918471b3714371927132715341b43121803270a8b995b873b891b7b475b175a19481738073b753ba43947154715371437182717031) = box27923_2_gram16_run32 :=
  run_from_eq row27923Orientation.signs 32 8 0xb2a6a295ba84a574a2749573b2739273b7534253ba43a891a791a3918471b3714371927132715341b43121803270a8b995b873b891b7b475b175a19481738073b753ba43947154715371437182717031 box27923_2_gram16_run0_eq (box27923_2_gram16_run32_eq)

def box27923_2_gram16 : Tree 12 := .close 40 0xb2a6a295ba84a574a2749573b2739273b7534253ba43a891a791a3918471b3714371927132715341b43121803270a8b995b873b891b7b475b175a19481738073b753ba43947154715371437182717031
private theorem box27923_2_gram16_checked : box27923_2_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram16_run (by decide +kernel)

private def box27923_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram15_right.bind (run row27923Orientation.signs 32 0x92a5a295a574a274927392534253a79195713271327095b873b885b791b7a2b6b175a194b783b273b1739173b753ba4394715471b371537143719271b73170313210))).map Grid.toRows)
private def box27923_2_gram17_run0 : Option (Grid 12) := box27923_2_gram17_run0Rows.map Grid.ofRows
private theorem box27923_2_gram17_run0_eq : (box27923_2_gram15_right.bind (run row27923Orientation.signs 32 0x92a5a295a574a274927392534253a79195713271327095b873b885b791b7a2b6b175a194b783b273b1739173b753ba4394715471b371537143719271b73170313210)) = box27923_2_gram17_run0 := by decide +kernel

private def box27923_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram17_run0.bind (run row27923Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box27923_2_gram17_run32 : Option (Grid 12) := box27923_2_gram17_run32Rows.map Grid.ofRows
private theorem box27923_2_gram17_run32_eq : (box27923_2_gram17_run0.bind (run row27923Orientation.signs 1 0x92a5)) = box27923_2_gram17_run32 := by decide +kernel

private theorem box27923_2_gram17_run : box27923_2_gram15_right.bind (run row27923Orientation.signs 33 0x92a5a295a574a274927392534253a79195713271327095b873b885b791b7a2b6b175a194b783b273b1739173b753ba4394715471b371537143719271b73170313210) = box27923_2_gram17_run32 :=
  run_from_eq row27923Orientation.signs 32 1 0x92a5a295a574a274927392534253a79195713271327095b873b885b791b7a2b6b175a194b783b273b1739173b753ba4394715471b371537143719271b73170313210 box27923_2_gram17_run0_eq (box27923_2_gram17_run32_eq)

def box27923_2_gram17 : Tree 12 := .close 33 0x92a5a295a574a274927392534253a79195713271327095b873b885b791b7a2b6b175a194b783b273b1739173b753ba4394715471b371537143719271b73170313210
private theorem box27923_2_gram17_checked : box27923_2_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram17_run (by decide +kernel)

def box27923_2_gram15 : Tree 12 := .split 29 0x218091b7b475b17580b4b7838273b0313210b398b475b175b783b973b1732180b398b97382739173b3874375b7839783b0738073b75353717031 1 7 (-74860611466207) box27923_2_gram16 box27923_2_gram17
private theorem box27923_2_gram15_checked : box27923_2_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram15_run box27923_2_gram15_left_eq box27923_2_gram15_right_eq box27923_2_gram16_checked box27923_2_gram17_checked

private def box27923_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram14_right.bind (run row27923Orientation.signs 10 0x213032104251213032109173213095b897833271))).map Grid.toRows)
private def box27923_2_gram18_run0 : Option (Grid 12) := box27923_2_gram18_run0Rows.map Grid.ofRows
private theorem box27923_2_gram18_run0_eq : (box27923_2_gram14_right.bind (run row27923Orientation.signs 10 0x213032104251213032109173213095b897833271)) = box27923_2_gram18_run0 := by decide +kernel

private theorem box27923_2_gram18_run : box27923_2_gram14_right.bind (run row27923Orientation.signs 10 0x213032104251213032109173213095b897833271) = box27923_2_gram18_run0 :=
  box27923_2_gram18_run0_eq

private def box27923_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram18_run0 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27923_2_gram18_left : Option (Grid 12) := box27923_2_gram18_leftRows.map Grid.ofRows
private theorem box27923_2_gram18_left_eq : splitChild? row27923Orientation.signs box27923_2_gram18_run0 0 0 1 7 (-74860611466207) false = box27923_2_gram18_left := by decide +kernel

private def box27923_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram18_run0 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27923_2_gram18_right : Option (Grid 12) := box27923_2_gram18_rightRows.map Grid.ofRows
private theorem box27923_2_gram18_right_eq : splitChild? row27923Orientation.signs box27923_2_gram18_run0 0 0 1 7 (-74860611466207) true = box27923_2_gram18_right := by decide +kernel

private def box27923_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram18_left.bind (run row27923Orientation.signs 12 0xb47543503210b78350212130b75350435471537143713271))).map Grid.toRows)
private def box27923_2_gram19_run0 : Option (Grid 12) := box27923_2_gram19_run0Rows.map Grid.ofRows
private theorem box27923_2_gram19_run0_eq : (box27923_2_gram18_left.bind (run row27923Orientation.signs 12 0xb47543503210b78350212130b75350435471537143713271)) = box27923_2_gram19_run0 := by decide +kernel

private theorem box27923_2_gram19_run : box27923_2_gram18_left.bind (run row27923Orientation.signs 12 0xb47543503210b78350212130b75350435471537143713271) = box27923_2_gram19_run0 :=
  box27923_2_gram19_run0_eq

private def box27923_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram19_run0 0 0 3 7 (103189073560732) false).map Grid.toRows)
private def box27923_2_gram19_left : Option (Grid 12) := box27923_2_gram19_leftRows.map Grid.ofRows
private theorem box27923_2_gram19_left_eq : splitChild? row27923Orientation.signs box27923_2_gram19_run0 0 0 3 7 (103189073560732) false = box27923_2_gram19_left := by decide +kernel

private def box27923_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram19_run0 0 0 3 7 (103189073560732) true).map Grid.toRows)
private def box27923_2_gram19_right : Option (Grid 12) := box27923_2_gram19_rightRows.map Grid.ofRows
private theorem box27923_2_gram19_right_eq : splitChild? row27923Orientation.signs box27923_2_gram19_run0 0 0 3 7 (103189073560732) true = box27923_2_gram19_right := by decide +kernel

private def box27923_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram19_left.bind (run row27923Orientation.signs 31 0x21a9a2b692a4a194a184a2749173b253ba43a79194718471527142712180b387a2b6b4758193b7839783b2739273827391738073b753ba43537143717031))).map Grid.toRows)
private def box27923_2_gram20_run0 : Option (Grid 12) := box27923_2_gram20_run0Rows.map Grid.ofRows
private theorem box27923_2_gram20_run0_eq : (box27923_2_gram19_left.bind (run row27923Orientation.signs 31 0x21a9a2b692a4a194a184a2749173b253ba43a79194718471527142712180b387a2b6b4758193b7839783b2739273827391738073b753ba43537143717031)) = box27923_2_gram20_run0 := by decide +kernel

private theorem box27923_2_gram20_run : box27923_2_gram19_left.bind (run row27923Orientation.signs 31 0x21a9a2b692a4a194a184a2749173b253ba43a79194718471527142712180b387a2b6b4758193b7839783b2739273827391738073b753ba43537143717031) = box27923_2_gram20_run0 :=
  box27923_2_gram20_run0_eq

def box27923_2_gram20 : Tree 12 := .close 31 0x21a9a2b692a4a194a184a2749173b253ba43a79194718471527142712180b387a2b6b4758193b7839783b2739273827391738073b753ba43537143717031
private theorem box27923_2_gram20_checked : box27923_2_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram20_run (by decide +kernel)

private def box27923_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram19_right.bind (run row27923Orientation.signs 32 0xa174a793a192a372a172a742a791a391a291a2819271427121303210a897a2b6a19492739173b253ba43947152712130b3989783b97382739173b753b453537143713271))).map Grid.toRows)
private def box27923_2_gram21_run0 : Option (Grid 12) := box27923_2_gram21_run0Rows.map Grid.ofRows
private theorem box27923_2_gram21_run0_eq : (box27923_2_gram19_right.bind (run row27923Orientation.signs 32 0xa174a793a192a372a172a742a791a391a291a2819271427121303210a897a2b6a19492739173b253ba43947152712130b3989783b97382739173b753b453537143713271)) = box27923_2_gram21_run0 := by decide +kernel

private def box27923_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram21_run0.bind (run row27923Orientation.signs 2 0xa174a793))).map Grid.toRows)
private def box27923_2_gram21_run32 : Option (Grid 12) := box27923_2_gram21_run32Rows.map Grid.ofRows
private theorem box27923_2_gram21_run32_eq : (box27923_2_gram21_run0.bind (run row27923Orientation.signs 2 0xa174a793)) = box27923_2_gram21_run32 := by decide +kernel

private theorem box27923_2_gram21_run : box27923_2_gram19_right.bind (run row27923Orientation.signs 34 0xa174a793a192a372a172a742a791a391a291a2819271427121303210a897a2b6a19492739173b253ba43947152712130b3989783b97382739173b753b453537143713271) = box27923_2_gram21_run32 :=
  run_from_eq row27923Orientation.signs 32 2 0xa174a793a192a372a172a742a791a391a291a2819271427121303210a897a2b6a19492739173b253ba43947152712130b3989783b97382739173b753b453537143713271 box27923_2_gram21_run0_eq (box27923_2_gram21_run32_eq)

def box27923_2_gram21 : Tree 12 := .close 34 0xa174a793a192a372a172a742a791a391a291a2819271427121303210a897a2b6a19492739173b253ba43947152712130b3989783b97382739173b753b453537143713271
private theorem box27923_2_gram21_checked : box27923_2_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram21_run (by decide +kernel)

def box27923_2_gram19 : Tree 12 := .split 12 0xb47543503210b78350212130b75350435471537143713271 3 7 (103189073560732) box27923_2_gram20 box27923_2_gram21
private theorem box27923_2_gram19_checked : box27923_2_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram19_run box27923_2_gram19_left_eq box27923_2_gram19_right_eq box27923_2_gram20_checked box27923_2_gram21_checked

private def box27923_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram18_right.bind (run row27923Orientation.signs 31 0x52a9a2b6a574a2749273ba53b253a352a791a391a574a174a79142712180a174a7918271a174a791a1949571947181939573917380735471537192717031))).map Grid.toRows)
private def box27923_2_gram22_run0 : Option (Grid 12) := box27923_2_gram22_run0Rows.map Grid.ofRows
private theorem box27923_2_gram22_run0_eq : (box27923_2_gram18_right.bind (run row27923Orientation.signs 31 0x52a9a2b6a574a2749273ba53b253a352a791a391a574a174a79142712180a174a7918271a174a791a1949571947181939573917380735471537192717031)) = box27923_2_gram22_run0 := by decide +kernel

private theorem box27923_2_gram22_run : box27923_2_gram18_right.bind (run row27923Orientation.signs 31 0x52a9a2b6a574a2749273ba53b253a352a791a391a574a174a79142712180a174a7918271a174a791a1949571947181939573917380735471537192717031) = box27923_2_gram22_run0 :=
  box27923_2_gram22_run0_eq

def box27923_2_gram22 : Tree 12 := .close 31 0x52a9a2b6a574a2749273ba53b253a352a791a391a574a174a79142712180a174a7918271a174a791a1949571947181939573917380735471537192717031
private theorem box27923_2_gram22_checked : box27923_2_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram22_run (by decide +kernel)

def box27923_2_gram18 : Tree 12 := .split 10 0x213032104251213032109173213095b897833271 1 7 (-74860611466207) box27923_2_gram19 box27923_2_gram22
private theorem box27923_2_gram18_checked : box27923_2_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box27923_2_gram18_run box27923_2_gram18_left_eq box27923_2_gram18_right_eq box27923_2_gram19_checked box27923_2_gram22_checked

def box27923_2_gram14 : Tree 12 := .split 2 0x85415471 3 7 (93687193013338) box27923_2_gram15 box27923_2_gram18
private theorem box27923_2_gram14_checked : box27923_2_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27923_2_gram14_run box27923_2_gram14_left_eq box27923_2_gram14_right_eq box27923_2_gram15_checked box27923_2_gram18_checked

def box27923_2_gram8 : Tree 12 := .split 3 0x9283b9738273 1 7 (-86682027774671) box27923_2_gram9 box27923_2_gram14
private theorem box27923_2_gram8_checked : box27923_2_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_2_gram8_run box27923_2_gram8_left_eq box27923_2_gram8_right_eq box27923_2_gram9_checked box27923_2_gram14_checked

def box27923_2_gram6 : Tree 12 := .split 0 0x0 3 7 (74683431918551) box27923_2_gram7 box27923_2_gram8
private theorem box27923_2_gram6_checked : box27923_2_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram6_run box27923_2_gram6_left_eq box27923_2_gram6_right_eq box27923_2_gram7_checked box27923_2_gram8_checked

private def box27923_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram5_right.bind (run row27923Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471))).map Grid.toRows)
private def box27923_2_gram23_run0 : Option (Grid 12) := box27923_2_gram23_run0Rows.map Grid.ofRows
private theorem box27923_2_gram23_run0_eq : (box27923_2_gram5_right.bind (run row27923Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471)) = box27923_2_gram23_run0 := by decide +kernel

private theorem box27923_2_gram23_run : box27923_2_gram5_right.bind (run row27923Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471) = box27923_2_gram23_run0 :=
  box27923_2_gram23_run0_eq

private def box27923_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram23_run0 0 0 3 7 (74683431918551) false).map Grid.toRows)
private def box27923_2_gram23_left : Option (Grid 12) := box27923_2_gram23_leftRows.map Grid.ofRows
private theorem box27923_2_gram23_left_eq : splitChild? row27923Orientation.signs box27923_2_gram23_run0 0 0 3 7 (74683431918551) false = box27923_2_gram23_left := by decide +kernel

private def box27923_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram23_run0 0 0 3 7 (74683431918551) true).map Grid.toRows)
private def box27923_2_gram23_right : Option (Grid 12) := box27923_2_gram23_rightRows.map Grid.ofRows
private theorem box27923_2_gram23_right_eq : splitChild? row27923Orientation.signs box27923_2_gram23_run0 0 0 3 7 (74683431918551) true = box27923_2_gram23_right := by decide +kernel

private def box27923_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27923_2_gram24_run0 : Option (Grid 12) := box27923_2_gram24_run0Rows.map Grid.ofRows
private theorem box27923_2_gram24_run0_eq : (box27923_2_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371)) = box27923_2_gram24_run0 := by decide +kernel

private theorem box27923_2_gram24_run : box27923_2_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371) = box27923_2_gram24_run0 :=
  box27923_2_gram24_run0_eq

def box27923_2_gram24 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27923_2_gram24_checked : box27923_2_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram24_run (by decide +kernel)

private def box27923_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram23_right.bind (run row27923Orientation.signs 32 0xa2b6a253ba43a543a352a395b475a574b753b253a791b78195715341327095b8b1759175a1949173857194714371703195b894b8b47543757154b7839783b97391738173b753857154715371))).map Grid.toRows)
private def box27923_2_gram25_run0 : Option (Grid 12) := box27923_2_gram25_run0Rows.map Grid.ofRows
private theorem box27923_2_gram25_run0_eq : (box27923_2_gram23_right.bind (run row27923Orientation.signs 32 0xa2b6a253ba43a543a352a395b475a574b753b253a791b78195715341327095b8b1759175a1949173857194714371703195b894b8b47543757154b7839783b97391738173b753857154715371)) = box27923_2_gram25_run0 := by decide +kernel

private def box27923_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram25_run0.bind (run row27923Orientation.signs 6 0xa2b6a253ba43a543a352a395))).map Grid.toRows)
private def box27923_2_gram25_run32 : Option (Grid 12) := box27923_2_gram25_run32Rows.map Grid.ofRows
private theorem box27923_2_gram25_run32_eq : (box27923_2_gram25_run0.bind (run row27923Orientation.signs 6 0xa2b6a253ba43a543a352a395)) = box27923_2_gram25_run32 := by decide +kernel

private theorem box27923_2_gram25_run : box27923_2_gram23_right.bind (run row27923Orientation.signs 38 0xa2b6a253ba43a543a352a395b475a574b753b253a791b78195715341327095b8b1759175a1949173857194714371703195b894b8b47543757154b7839783b97391738173b753857154715371) = box27923_2_gram25_run32 :=
  run_from_eq row27923Orientation.signs 32 6 0xa2b6a253ba43a543a352a395b475a574b753b253a791b78195715341327095b8b1759175a1949173857194714371703195b894b8b47543757154b7839783b97391738173b753857154715371 box27923_2_gram25_run0_eq (box27923_2_gram25_run32_eq)

def box27923_2_gram25 : Tree 12 := .close 38 0xa2b6a253ba43a543a352a395b475a574b753b253a791b78195715341327095b8b1759175a1949173857194714371703195b894b8b47543757154b7839783b97391738173b753857154715371
private theorem box27923_2_gram25_checked : box27923_2_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram25_run (by decide +kernel)

def box27923_2_gram23 : Tree 12 := .split 13 0x7154547171545471715454717154547171545471854171545471 3 7 (74683431918551) box27923_2_gram24 box27923_2_gram25
private theorem box27923_2_gram23_checked : box27923_2_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27923_2_gram23_run box27923_2_gram23_left_eq box27923_2_gram23_right_eq box27923_2_gram24_checked box27923_2_gram25_checked

def box27923_2_gram5 : Tree 12 := .split 2 0x73b8b753 1 7 (-63039195157743) box27923_2_gram6 box27923_2_gram23
theorem box27923_2_gram5_checked : box27923_2_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram5_run box27923_2_gram5_left_eq box27923_2_gram5_right_eq box27923_2_gram6_checked box27923_2_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
