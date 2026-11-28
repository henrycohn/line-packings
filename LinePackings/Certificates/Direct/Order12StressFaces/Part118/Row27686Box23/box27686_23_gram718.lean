module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram717_left.bind (run row27686Orientation.signs 16 0x76536152923021303210437552732173713287a175a154a15371632121303210))).map Grid.toRows)
private def box27686_23_gram718_run0 : Option (Grid 12) := box27686_23_gram718_run0Rows.map Grid.ofRows
private theorem box27686_23_gram718_run0_eq : (box27686_23_gram717_left.bind (run row27686Orientation.signs 16 0x76536152923021303210437552732173713287a175a154a15371632121303210)) = box27686_23_gram718_run0 := by decide +kernel

private theorem box27686_23_gram718_run : box27686_23_gram717_left.bind (run row27686Orientation.signs 16 0x76536152923021303210437552732173713287a175a154a15371632121303210) = box27686_23_gram718_run0 :=
  box27686_23_gram718_run0_eq

private def box27686_23_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram718_run0 0 0 1 7 (-57618492793900) false).map Grid.toRows)
private def box27686_23_gram718_left : Option (Grid 12) := box27686_23_gram718_leftRows.map Grid.ofRows
private theorem box27686_23_gram718_left_eq : splitChild? row27686Orientation.signs box27686_23_gram718_run0 0 0 1 7 (-57618492793900) false = box27686_23_gram718_left := by decide +kernel

private def box27686_23_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram718_run0 0 0 1 7 (-57618492793900) true).map Grid.toRows)
private def box27686_23_gram718_right : Option (Grid 12) := box27686_23_gram718_rightRows.map Grid.ofRows
private theorem box27686_23_gram718_right_eq : splitChild? row27686Orientation.signs box27686_23_gram718_run0 0 0 1 7 (-57618492793900) true = box27686_23_gram718_right := by decide +kernel

private def box27686_23_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram718_left.bind (run row27686Orientation.signs 5 0x403187a39143a3714371))).map Grid.toRows)
private def box27686_23_gram719_run0 : Option (Grid 12) := box27686_23_gram719_run0Rows.map Grid.ofRows
private theorem box27686_23_gram719_run0_eq : (box27686_23_gram718_left.bind (run row27686Orientation.signs 5 0x403187a39143a3714371)) = box27686_23_gram719_run0 := by decide +kernel

private theorem box27686_23_gram719_run : box27686_23_gram718_left.bind (run row27686Orientation.signs 5 0x403187a39143a3714371) = box27686_23_gram719_run0 :=
  box27686_23_gram719_run0_eq

private def box27686_23_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram719_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram719_left : Option (Grid 12) := box27686_23_gram719_leftRows.map Grid.ofRows
private theorem box27686_23_gram719_left_eq : splitChild? row27686Orientation.signs box27686_23_gram719_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram719_left := by decide +kernel

private def box27686_23_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram719_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram719_right : Option (Grid 12) := box27686_23_gram719_rightRows.map Grid.ofRows
private theorem box27686_23_gram719_right_eq : splitChild? row27686Orientation.signs box27686_23_gram719_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram719_right := by decide +kernel

private def box27686_23_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram719_left.bind (run row27686Orientation.signs 32 0x61a58493a273217363527032a621a02198402130321061a58493a273527321735371a62198402130321021738073703275a1a4718471321021303210217384328271423140312130321087a375a3a27382732173a073a37143717031))).map Grid.toRows)
private def box27686_23_gram720_run0 : Option (Grid 12) := box27686_23_gram720_run0Rows.map Grid.ofRows
private theorem box27686_23_gram720_run0_eq : (box27686_23_gram719_left.bind (run row27686Orientation.signs 32 0x61a58493a273217363527032a621a02198402130321061a58493a273527321735371a62198402130321021738073703275a1a4718471321021303210217384328271423140312130321087a375a3a27382732173a073a37143717031)) = box27686_23_gram720_run0 := by decide +kernel

private def box27686_23_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram720_run0.bind (run row27686Orientation.signs 14 0x61a58493a273217363527032a621a02198402130321061a58493a273))).map Grid.toRows)
private def box27686_23_gram720_run32 : Option (Grid 12) := box27686_23_gram720_run32Rows.map Grid.ofRows
private theorem box27686_23_gram720_run32_eq : (box27686_23_gram720_run0.bind (run row27686Orientation.signs 14 0x61a58493a273217363527032a621a02198402130321061a58493a273)) = box27686_23_gram720_run32 := by decide +kernel

private theorem box27686_23_gram720_run : box27686_23_gram719_left.bind (run row27686Orientation.signs 46 0x61a58493a273217363527032a621a02198402130321061a58493a273527321735371a62198402130321021738073703275a1a4718471321021303210217384328271423140312130321087a375a3a27382732173a073a37143717031) = box27686_23_gram720_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a58493a273217363527032a621a02198402130321061a58493a273527321735371a62198402130321021738073703275a1a4718471321021303210217384328271423140312130321087a375a3a27382732173a073a37143717031 box27686_23_gram720_run0_eq (box27686_23_gram720_run32_eq)

private def box27686_23_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram720_run32 0 0 1 10 (124533535333562) false).map Grid.toRows)
private def box27686_23_gram720_left : Option (Grid 12) := box27686_23_gram720_leftRows.map Grid.ofRows
private theorem box27686_23_gram720_left_eq : splitChild? row27686Orientation.signs box27686_23_gram720_run32 0 0 1 10 (124533535333562) false = box27686_23_gram720_left := by decide +kernel

private def box27686_23_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram720_run32 0 0 1 10 (124533535333562) true).map Grid.toRows)
private def box27686_23_gram720_right : Option (Grid 12) := box27686_23_gram720_rightRows.map Grid.ofRows
private theorem box27686_23_gram720_right_eq : splitChild? row27686Orientation.signs box27686_23_gram720_run32 0 0 1 10 (124533535333562) true = box27686_23_gram720_right := by decide +kernel

private def box27686_23_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram720_left.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b686219840961086b998b661a590a38493a98360727632a621862176219840961086b998b661a584938273607263527632a62186217621a9409840961086b998b661a587a384938273527380739143607263527632a471847153714371a62186217621a3216321a0219840961061a587a375a38493a273827352738073914360727632713287a175a1a6217621a321984021303210))).map Grid.toRows)
private def box27686_23_gram721_run0 : Option (Grid 12) := box27686_23_gram721_run0Rows.map Grid.ofRows
private theorem box27686_23_gram721_run0_eq : (box27686_23_gram720_left.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b686219840961086b998b661a590a38493a98360727632a621862176219840961086b998b661a584938273607263527632a62186217621a9409840961086b998b661a587a384938273527380739143607263527632a471847153714371a62186217621a3216321a0219840961061a587a375a38493a273827352738073914360727632713287a175a1a6217621a321984021303210)) = box27686_23_gram721_run0 := by decide +kernel

private def box27686_23_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram721_run0.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b686219840961086b998b661a590a38493a98360727632a621862176219840961086b998b661a584938273607263527632a62186217621a9409840961086b998b661a587a384938273527380739143607263527632))).map Grid.toRows)
private def box27686_23_gram721_run32 : Option (Grid 12) := box27686_23_gram721_run32Rows.map Grid.ofRows
private theorem box27686_23_gram721_run32_eq : (box27686_23_gram721_run0.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b686219840961086b998b661a590a38493a98360727632a621862176219840961086b998b661a584938273607263527632a62186217621a9409840961086b998b661a587a384938273527380739143607263527632)) = box27686_23_gram721_run32 := by decide +kernel

private def box27686_23_gram721_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram721_run32.bind (run row27686Orientation.signs 15 0x536263b996b8b39898b686219840961086b998b661a590a38493a9836072))).map Grid.toRows)
private def box27686_23_gram721_run64 : Option (Grid 12) := box27686_23_gram721_run64Rows.map Grid.ofRows
private theorem box27686_23_gram721_run64_eq : (box27686_23_gram721_run32.bind (run row27686Orientation.signs 15 0x536263b996b8b39898b686219840961086b998b661a590a38493a9836072)) = box27686_23_gram721_run64 := by decide +kernel

private theorem box27686_23_gram721_run : box27686_23_gram720_left.bind (run row27686Orientation.signs 79 0x536263b996b8b39898b686219840961086b998b661a590a38493a98360727632a621862176219840961086b998b661a584938273607263527632a62186217621a9409840961086b998b661a587a384938273527380739143607263527632a471847153714371a62186217621a3216321a0219840961061a587a375a38493a273827352738073914360727632713287a175a1a6217621a321984021303210) = box27686_23_gram721_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x536263b996b8b39898b686219840961086b998b661a590a38493a98360727632a621862176219840961086b998b661a584938273607263527632a62186217621a9409840961086b998b661a587a384938273527380739143607263527632a471847153714371a62186217621a3216321a0219840961061a587a375a38493a273827352738073914360727632713287a175a1a6217621a321984021303210 box27686_23_gram721_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x536263b996b8b39898b686219840961086b998b661a590a38493a98360727632a621862176219840961086b998b661a584938273607263527632a62186217621a9409840961086b998b661a587a384938273527380739143607263527632 box27686_23_gram721_run32_eq (box27686_23_gram721_run64_eq))

def box27686_23_gram721 : Tree 12 := .close 79 0x536263b996b8b39898b686219840961086b998b661a590a38493a98360727632a621862176219840961086b998b661a584938273607263527632a62186217621a9409840961086b998b661a587a384938273527380739143607263527632a471847153714371a62186217621a3216321a0219840961061a587a375a38493a273827352738073914360727632713287a175a1a6217621a321984021303210
private theorem box27686_23_gram721_checked : box27686_23_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram720_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram721_run (by decide +kernel)

private def box27686_23_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram720_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a953975395626321a940961061a592a390a3a6935273a95395439143607295626352605254a1a471537143715031a6217621a0215021a940961061a592a390a3a2735273914360727632713275a1a471a371a6217621a021a94021303210))).map Grid.toRows)
private def box27686_23_gram722_run0 : Option (Grid 12) := box27686_23_gram722_run0Rows.map Grid.ofRows
private theorem box27686_23_gram722_run0_eq : (box27686_23_gram720_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a953975395626321a940961061a592a390a3a6935273a95395439143607295626352605254a1a471537143715031a6217621a0215021a940961061a592a390a3a2735273914360727632713275a1a471a371a6217621a021a94021303210)) = box27686_23_gram722_run0 := by decide +kernel

private def box27686_23_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram722_run0.bind (run row27686Orientation.signs 20 0x529696a5957492a3a693a953975395626321a940961061a592a390a3a6935273a953954391436072))).map Grid.toRows)
private def box27686_23_gram722_run32 : Option (Grid 12) := box27686_23_gram722_run32Rows.map Grid.ofRows
private theorem box27686_23_gram722_run32_eq : (box27686_23_gram722_run0.bind (run row27686Orientation.signs 20 0x529696a5957492a3a693a953975395626321a940961061a592a390a3a6935273a953954391436072)) = box27686_23_gram722_run32 := by decide +kernel

private theorem box27686_23_gram722_run : box27686_23_gram720_right.bind (run row27686Orientation.signs 52 0x529696a5957492a3a693a953975395626321a940961061a592a390a3a6935273a95395439143607295626352605254a1a471537143715031a6217621a0215021a940961061a592a390a3a2735273914360727632713275a1a471a371a6217621a021a94021303210) = box27686_23_gram722_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x529696a5957492a3a693a953975395626321a940961061a592a390a3a6935273a95395439143607295626352605254a1a471537143715031a6217621a0215021a940961061a592a390a3a2735273914360727632713275a1a471a371a6217621a021a94021303210 box27686_23_gram722_run0_eq (box27686_23_gram722_run32_eq)

def box27686_23_gram722 : Tree 12 := .close 52 0x529696a5957492a3a693a953975395626321a940961061a592a390a3a6935273a95395439143607295626352605254a1a471537143715031a6217621a0215021a940961061a592a390a3a2735273914360727632713275a1a471a371a6217621a021a94021303210
private theorem box27686_23_gram722_checked : box27686_23_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram720_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram722_run (by decide +kernel)

def box27686_23_gram720 : Tree 12 := .split 46 0x61a58493a273217363527032a621a02198402130321061a58493a273527321735371a62198402130321021738073703275a1a4718471321021303210217384328271423140312130321087a375a3a27382732173a073a37143717031 1 10 (124533535333562) box27686_23_gram721 box27686_23_gram722
private theorem box27686_23_gram720_checked : box27686_23_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram719_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram720_run box27686_23_gram720_left_eq box27686_23_gram720_right_eq box27686_23_gram721_checked box27686_23_gram722_checked

private def box27686_23_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram719_right.bind (run row27686Orientation.signs 11 0x21303210a2732173703221303210213032102173a073))).map Grid.toRows)
private def box27686_23_gram723_run0 : Option (Grid 12) := box27686_23_gram723_run0Rows.map Grid.ofRows
private theorem box27686_23_gram723_run0_eq : (box27686_23_gram719_right.bind (run row27686Orientation.signs 11 0x21303210a2732173703221303210213032102173a073)) = box27686_23_gram723_run0 := by decide +kernel

private theorem box27686_23_gram723_run : box27686_23_gram719_right.bind (run row27686Orientation.signs 11 0x21303210a2732173703221303210213032102173a073) = box27686_23_gram723_run0 :=
  box27686_23_gram723_run0_eq

private def box27686_23_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram723_run0 0 0 1 10 (124533535333562) false).map Grid.toRows)
private def box27686_23_gram723_left : Option (Grid 12) := box27686_23_gram723_leftRows.map Grid.ofRows
private theorem box27686_23_gram723_left_eq : splitChild? row27686Orientation.signs box27686_23_gram723_run0 0 0 1 10 (124533535333562) false = box27686_23_gram723_left := by decide +kernel

private def box27686_23_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram723_run0 0 0 1 10 (124533535333562) true).map Grid.toRows)
private def box27686_23_gram723_right : Option (Grid 12) := box27686_23_gram723_rightRows.map Grid.ofRows
private theorem box27686_23_gram723_right_eq : splitChild? row27686Orientation.signs box27686_23_gram723_run0 0 0 1 10 (124533535333562) true = box27686_23_gram723_right := by decide +kernel

private def box27686_23_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram723_left.bind (run row27686Orientation.signs 16 0xa9406052a0515031527350735371a02161a5957487a375a375a1a471a371a621))).map Grid.toRows)
private def box27686_23_gram724_run0 : Option (Grid 12) := box27686_23_gram724_run0Rows.map Grid.ofRows
private theorem box27686_23_gram724_run0_eq : (box27686_23_gram723_left.bind (run row27686Orientation.signs 16 0xa9406052a0515031527350735371a02161a5957487a375a375a1a471a371a621)) = box27686_23_gram724_run0 := by decide +kernel

private theorem box27686_23_gram724_run : box27686_23_gram723_left.bind (run row27686Orientation.signs 16 0xa9406052a0515031527350735371a02161a5957487a375a375a1a471a371a621) = box27686_23_gram724_run0 :=
  box27686_23_gram724_run0_eq

private def box27686_23_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram724_run0 0 0 1 7 (-64602569463087) false).map Grid.toRows)
private def box27686_23_gram724_left : Option (Grid 12) := box27686_23_gram724_leftRows.map Grid.ofRows
private theorem box27686_23_gram724_left_eq : splitChild? row27686Orientation.signs box27686_23_gram724_run0 0 0 1 7 (-64602569463087) false = box27686_23_gram724_left := by decide +kernel

private def box27686_23_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram724_run0 0 0 1 7 (-64602569463087) true).map Grid.toRows)
private def box27686_23_gram724_right : Option (Grid 12) := box27686_23_gram724_rightRows.map Grid.ofRows
private theorem box27686_23_gram724_right_eq : splitChild? row27686Orientation.signs box27686_23_gram724_run0 0 0 1 7 (-64602569463087) true = box27686_23_gram724_right := by decide +kernel

private def box27686_23_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram724_left.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a9835273975395629652635254715371a621a9409840961084a7957487a392a390a380a38493a983a2735273a073985397539543914375a154a18571a4715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram725_run0 : Option (Grid 12) := box27686_23_gram725_run0Rows.map Grid.ofRows
private theorem box27686_23_gram725_run0_eq : (box27686_23_gram724_left.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a9835273975395629652635254715371a621a9409840961084a7957487a392a390a380a38493a983a2735273a073985397539543914375a154a18571a4715471a371537143717031)) = box27686_23_gram725_run0 := by decide +kernel

private def box27686_23_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram725_run0.bind (run row27686Orientation.signs 9 0x529696a5957492a3a693a983527397539562))).map Grid.toRows)
private def box27686_23_gram725_run32 : Option (Grid 12) := box27686_23_gram725_run32Rows.map Grid.ofRows
private theorem box27686_23_gram725_run32_eq : (box27686_23_gram725_run0.bind (run row27686Orientation.signs 9 0x529696a5957492a3a693a983527397539562)) = box27686_23_gram725_run32 := by decide +kernel

private theorem box27686_23_gram725_run : box27686_23_gram724_left.bind (run row27686Orientation.signs 41 0x529696a5957492a3a693a9835273975395629652635254715371a621a9409840961084a7957487a392a390a380a38493a983a2735273a073985397539543914375a154a18571a4715471a371537143717031) = box27686_23_gram725_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x529696a5957492a3a693a9835273975395629652635254715371a621a9409840961084a7957487a392a390a380a38493a983a2735273a073985397539543914375a154a18571a4715471a371537143717031 box27686_23_gram725_run0_eq (box27686_23_gram725_run32_eq)

def box27686_23_gram725 : Tree 12 := .close 41 0x529696a5957492a3a693a9835273975395629652635254715371a621a9409840961084a7957487a392a390a380a38493a983a2735273a073985397539543914375a154a18571a4715471a371537143717031
private theorem box27686_23_gram725_checked : box27686_23_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram724_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram725_run (by decide +kernel)

private def box27686_23_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram724_right.bind (run row27686Orientation.signs 32 0x96b898b686a585a3a6938573a953956296526352a94098409610321084a7957487a392a390a380a38493a983a27352732173a0738073985397539543914387a175a154a18571a471a37153714371))).map Grid.toRows)
private def box27686_23_gram726_run0 : Option (Grid 12) := box27686_23_gram726_run0Rows.map Grid.ofRows
private theorem box27686_23_gram726_run0_eq : (box27686_23_gram724_right.bind (run row27686Orientation.signs 32 0x96b898b686a585a3a6938573a953956296526352a94098409610321084a7957487a392a390a380a38493a983a27352732173a0738073985397539543914387a175a154a18571a471a37153714371)) = box27686_23_gram726_run0 := by decide +kernel

private def box27686_23_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram726_run0.bind (run row27686Orientation.signs 7 0x96b898b686a585a3a6938573a953))).map Grid.toRows)
private def box27686_23_gram726_run32 : Option (Grid 12) := box27686_23_gram726_run32Rows.map Grid.ofRows
private theorem box27686_23_gram726_run32_eq : (box27686_23_gram726_run0.bind (run row27686Orientation.signs 7 0x96b898b686a585a3a6938573a953)) = box27686_23_gram726_run32 := by decide +kernel

private theorem box27686_23_gram726_run : box27686_23_gram724_right.bind (run row27686Orientation.signs 39 0x96b898b686a585a3a6938573a953956296526352a94098409610321084a7957487a392a390a380a38493a983a27352732173a0738073985397539543914387a175a154a18571a471a37153714371) = box27686_23_gram726_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b686a585a3a6938573a953956296526352a94098409610321084a7957487a392a390a380a38493a983a27352732173a0738073985397539543914387a175a154a18571a471a37153714371 box27686_23_gram726_run0_eq (box27686_23_gram726_run32_eq)

def box27686_23_gram726 : Tree 12 := .close 39 0x96b898b686a585a3a6938573a953956296526352a94098409610321084a7957487a392a390a380a38493a983a27352732173a0738073985397539543914387a175a154a18571a471a37153714371
private theorem box27686_23_gram726_checked : box27686_23_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram726_run (by decide +kernel)

def box27686_23_gram724 : Tree 12 := .split 16 0xa9406052a0515031527350735371a02161a5957487a375a375a1a471a371a621 1 7 (-64602569463087) box27686_23_gram725 box27686_23_gram726
private theorem box27686_23_gram724_checked : box27686_23_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram723_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram724_run box27686_23_gram724_left_eq box27686_23_gram724_right_eq box27686_23_gram725_checked box27686_23_gram726_checked

private def box27686_23_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram723_right.bind (run row27686Orientation.signs 29 0xa94090a37632a940961090a363526052a051a6218621a94061a595748273527350735371a621a02161a587a3a27375a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_23_gram727_run0 : Option (Grid 12) := box27686_23_gram727_run0Rows.map Grid.ofRows
private theorem box27686_23_gram727_run0_eq : (box27686_23_gram723_right.bind (run row27686Orientation.signs 29 0xa94090a37632a940961090a363526052a051a6218621a94061a595748273527350735371a621a02161a587a3a27375a182a1a471a371a031a621)) = box27686_23_gram727_run0 := by decide +kernel

private theorem box27686_23_gram727_run : box27686_23_gram723_right.bind (run row27686Orientation.signs 29 0xa94090a37632a940961090a363526052a051a6218621a94061a595748273527350735371a621a02161a587a3a27375a182a1a471a371a031a621) = box27686_23_gram727_run0 :=
  box27686_23_gram727_run0_eq

private def box27686_23_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram727_run0 0 0 1 7 (-64602569463087) false).map Grid.toRows)
private def box27686_23_gram727_left : Option (Grid 12) := box27686_23_gram727_leftRows.map Grid.ofRows
private theorem box27686_23_gram727_left_eq : splitChild? row27686Orientation.signs box27686_23_gram727_run0 0 0 1 7 (-64602569463087) false = box27686_23_gram727_left := by decide +kernel

private def box27686_23_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram727_run0 0 0 1 7 (-64602569463087) true).map Grid.toRows)
private def box27686_23_gram727_right : Option (Grid 12) := box27686_23_gram727_rightRows.map Grid.ofRows
private theorem box27686_23_gram727_right_eq : splitChild? row27686Orientation.signs box27686_23_gram727_run0 0 0 1 7 (-64602569463087) true = box27686_23_gram727_right := by decide +kernel

private def box27686_23_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram727_left.bind (run row27686Orientation.signs 32 0x7052529696a5957492a3a693a953975395629652635254715371a940957496a375a392a390a3a983a2735273a07398539753954375a18571a4715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram728_run0 : Option (Grid 12) := box27686_23_gram728_run0Rows.map Grid.ofRows
private theorem box27686_23_gram728_run0_eq : (box27686_23_gram727_left.bind (run row27686Orientation.signs 32 0x7052529696a5957492a3a693a953975395629652635254715371a940957496a375a392a390a3a983a2735273a07398539753954375a18571a4715471a371537143717031)) = box27686_23_gram728_run0 := by decide +kernel

private def box27686_23_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram728_run0.bind (run row27686Orientation.signs 2 0x70525296))).map Grid.toRows)
private def box27686_23_gram728_run32 : Option (Grid 12) := box27686_23_gram728_run32Rows.map Grid.ofRows
private theorem box27686_23_gram728_run32_eq : (box27686_23_gram728_run0.bind (run row27686Orientation.signs 2 0x70525296)) = box27686_23_gram728_run32 := by decide +kernel

private theorem box27686_23_gram728_run : box27686_23_gram727_left.bind (run row27686Orientation.signs 34 0x7052529696a5957492a3a693a953975395629652635254715371a940957496a375a392a390a3a983a2735273a07398539753954375a18571a4715471a371537143717031) = box27686_23_gram728_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7052529696a5957492a3a693a953975395629652635254715371a940957496a375a392a390a3a983a2735273a07398539753954375a18571a4715471a371537143717031 box27686_23_gram728_run0_eq (box27686_23_gram728_run32_eq)

def box27686_23_gram728 : Tree 12 := .close 34 0x7052529696a5957492a3a693a953975395629652635254715371a940957496a375a392a390a3a983a2735273a07398539753954375a18571a4715471a371537143717031
private theorem box27686_23_gram728_checked : box27686_23_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram727_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram728_run (by decide +kernel)

private def box27686_23_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram727_right.bind (run row27686Orientation.signs 32 0x7641762164902130321096b898b696a586a564a561a5957490a3a69385732173a953985397539543607295626352605270325471537150314031a6217621a021a94021309610321086b998b6617587a396a375a392a390a38573a27352732173a07398539543914363726072635287a175a154a18571a471a3715371437170317621))).map Grid.toRows)
private def box27686_23_gram729_run0 : Option (Grid 12) := box27686_23_gram729_run0Rows.map Grid.ofRows
private theorem box27686_23_gram729_run0_eq : (box27686_23_gram727_right.bind (run row27686Orientation.signs 32 0x7641762164902130321096b898b696a586a564a561a5957490a3a69385732173a953985397539543607295626352605270325471537150314031a6217621a021a94021309610321086b998b6617587a396a375a392a390a38573a27352732173a07398539543914363726072635287a175a154a18571a471a3715371437170317621)) = box27686_23_gram729_run0 := by decide +kernel

private def box27686_23_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram729_run0.bind (run row27686Orientation.signs 32 0x7641762164902130321096b898b696a586a564a561a5957490a3a69385732173a953985397539543607295626352605270325471537150314031a6217621a021a940))).map Grid.toRows)
private def box27686_23_gram729_run32 : Option (Grid 12) := box27686_23_gram729_run32Rows.map Grid.ofRows
private theorem box27686_23_gram729_run32_eq : (box27686_23_gram729_run0.bind (run row27686Orientation.signs 32 0x7641762164902130321096b898b696a586a564a561a5957490a3a69385732173a953985397539543607295626352605270325471537150314031a6217621a021a940)) = box27686_23_gram729_run32 := by decide +kernel

private def box27686_23_gram729_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram729_run32.bind (run row27686Orientation.signs 1 0x7641))).map Grid.toRows)
private def box27686_23_gram729_run64 : Option (Grid 12) := box27686_23_gram729_run64Rows.map Grid.ofRows
private theorem box27686_23_gram729_run64_eq : (box27686_23_gram729_run32.bind (run row27686Orientation.signs 1 0x7641)) = box27686_23_gram729_run64 := by decide +kernel

private theorem box27686_23_gram729_run : box27686_23_gram727_right.bind (run row27686Orientation.signs 65 0x7641762164902130321096b898b696a586a564a561a5957490a3a69385732173a953985397539543607295626352605270325471537150314031a6217621a021a94021309610321086b998b6617587a396a375a392a390a38573a27352732173a07398539543914363726072635287a175a154a18571a471a3715371437170317621) = box27686_23_gram729_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x7641762164902130321096b898b696a586a564a561a5957490a3a69385732173a953985397539543607295626352605270325471537150314031a6217621a021a94021309610321086b998b6617587a396a375a392a390a38573a27352732173a07398539543914363726072635287a175a154a18571a471a3715371437170317621 box27686_23_gram729_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x7641762164902130321096b898b696a586a564a561a5957490a3a69385732173a953985397539543607295626352605270325471537150314031a6217621a021a940 box27686_23_gram729_run32_eq (box27686_23_gram729_run64_eq))

def box27686_23_gram729 : Tree 12 := .close 65 0x7641762164902130321096b898b696a586a564a561a5957490a3a69385732173a953985397539543607295626352605270325471537150314031a6217621a021a94021309610321086b998b6617587a396a375a392a390a38573a27352732173a07398539543914363726072635287a175a154a18571a471a3715371437170317621
private theorem box27686_23_gram729_checked : box27686_23_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram727_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram729_run (by decide +kernel)

def box27686_23_gram727 : Tree 12 := .split 29 0xa94090a37632a940961090a363526052a051a6218621a94061a595748273527350735371a621a02161a587a3a27375a182a1a471a371a031a621 1 7 (-64602569463087) box27686_23_gram728 box27686_23_gram729
private theorem box27686_23_gram727_checked : box27686_23_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram723_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram727_run box27686_23_gram727_left_eq box27686_23_gram727_right_eq box27686_23_gram728_checked box27686_23_gram729_checked

def box27686_23_gram723 : Tree 12 := .split 11 0x21303210a2732173703221303210213032102173a073 1 10 (124533535333562) box27686_23_gram724 box27686_23_gram727
private theorem box27686_23_gram723_checked : box27686_23_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram719_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram723_run box27686_23_gram723_left_eq box27686_23_gram723_right_eq box27686_23_gram724_checked box27686_23_gram727_checked

def box27686_23_gram719 : Tree 12 := .split 5 0x403187a39143a3714371 3 7 (-16666236474296) box27686_23_gram720 box27686_23_gram723
private theorem box27686_23_gram719_checked : box27686_23_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram718_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram719_run box27686_23_gram719_left_eq box27686_23_gram719_right_eq box27686_23_gram720_checked box27686_23_gram723_checked

private def box27686_23_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram718_right.bind (run row27686Orientation.signs 32 0x60546493964363726072964264715471437140317621732163216450213032106375617575a32173643271325471a37153714371507142317621732160215021923021307120321052732173703275a1327170317321))).map Grid.toRows)
private def box27686_23_gram730_run0 : Option (Grid 12) := box27686_23_gram730_run0Rows.map Grid.ofRows
private theorem box27686_23_gram730_run0_eq : (box27686_23_gram718_right.bind (run row27686Orientation.signs 32 0x60546493964363726072964264715471437140317621732163216450213032106375617575a32173643271325471a37153714371507142317621732160215021923021307120321052732173703275a1327170317321)) = box27686_23_gram730_run0 := by decide +kernel

private def box27686_23_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram730_run0.bind (run row27686Orientation.signs 11 0x60546493964363726072964264715471437140317621))).map Grid.toRows)
private def box27686_23_gram730_run32 : Option (Grid 12) := box27686_23_gram730_run32Rows.map Grid.ofRows
private theorem box27686_23_gram730_run32_eq : (box27686_23_gram730_run0.bind (run row27686Orientation.signs 11 0x60546493964363726072964264715471437140317621)) = box27686_23_gram730_run32 := by decide +kernel

private theorem box27686_23_gram730_run : box27686_23_gram718_right.bind (run row27686Orientation.signs 43 0x60546493964363726072964264715471437140317621732163216450213032106375617575a32173643271325471a37153714371507142317621732160215021923021307120321052732173703275a1327170317321) = box27686_23_gram730_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x60546493964363726072964264715471437140317621732163216450213032106375617575a32173643271325471a37153714371507142317621732160215021923021307120321052732173703275a1327170317321 box27686_23_gram730_run0_eq (box27686_23_gram730_run32_eq)

def box27686_23_gram730 : Tree 12 := .close 43 0x60546493964363726072964264715471437140317621732163216450213032106375617575a32173643271325471a37153714371507142317621732160215021923021307120321052732173703275a1327170317321
private theorem box27686_23_gram730_checked : box27686_23_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram718_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram730_run (by decide +kernel)

def box27686_23_gram718 : Tree 12 := .split 16 0x76536152923021303210437552732173713287a175a154a15371632121303210 1 7 (-57618492793900) box27686_23_gram719 box27686_23_gram730
theorem box27686_23_gram718_checked : box27686_23_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram717_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram718_run box27686_23_gram718_left_eq box27686_23_gram718_right_eq box27686_23_gram719_checked box27686_23_gram730_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
