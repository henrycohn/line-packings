module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram86_right.bind (run row27919Orientation.signs 23 0x703242813210213032102130321021303210502121303210b0959783827398402130321021738073975332717031))).map Grid.toRows)
private def box27919_9_gram134_run0 : Option (Grid 12) := box27919_9_gram134_run0Rows.map Grid.ofRows
private theorem box27919_9_gram134_run0_eq : (box27919_9_gram86_right.bind (run row27919Orientation.signs 23 0x703242813210213032102130321021303210502121303210b0959783827398402130321021738073975332717031)) = box27919_9_gram134_run0 := by decide +kernel

private theorem box27919_9_gram134_run : box27919_9_gram86_right.bind (run row27919Orientation.signs 23 0x703242813210213032102130321021303210502121303210b0959783827398402130321021738073975332717031) = box27919_9_gram134_run0 :=
  box27919_9_gram134_run0_eq

private def box27919_9_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram134_run0 0 0 1 7 (-91983619744444) false).map Grid.toRows)
private def box27919_9_gram134_left : Option (Grid 12) := box27919_9_gram134_leftRows.map Grid.ofRows
private theorem box27919_9_gram134_left_eq : splitChild? row27919Orientation.signs box27919_9_gram134_run0 0 0 1 7 (-91983619744444) false = box27919_9_gram134_left := by decide +kernel

private def box27919_9_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram134_run0 0 0 1 7 (-91983619744444) true).map Grid.toRows)
private def box27919_9_gram134_right : Option (Grid 12) := box27919_9_gram134_rightRows.map Grid.ofRows
private theorem box27919_9_gram134_right_eq : splitChild? row27919Orientation.signs box27919_9_gram134_run0 0 0 1 7 (-91983619744444) true = box27919_9_gram134_right := by decide +kernel

private def box27919_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram134_left.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_9_gram135_run0 : Option (Grid 12) := box27919_9_gram135_run0Rows.map Grid.ofRows
private theorem box27919_9_gram135_run0_eq : (box27919_9_gram134_left.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_9_gram135_run0 := by decide +kernel

private theorem box27919_9_gram135_run : box27919_9_gram134_left.bind (run row27919Orientation.signs 2 0x31203271) = box27919_9_gram135_run0 :=
  box27919_9_gram135_run0_eq

def box27919_9_gram135 : Tree 12 := .close 2 0x31203271
private theorem box27919_9_gram135_checked : box27919_9_gram135.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram134_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram135_run (by decide +kernel)

private def box27919_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram134_right.bind (run row27919Orientation.signs 4 0x8521435097839870))).map Grid.toRows)
private def box27919_9_gram136_run0 : Option (Grid 12) := box27919_9_gram136_run0Rows.map Grid.ofRows
private theorem box27919_9_gram136_run0_eq : (box27919_9_gram134_right.bind (run row27919Orientation.signs 4 0x8521435097839870)) = box27919_9_gram136_run0 := by decide +kernel

private theorem box27919_9_gram136_run : box27919_9_gram134_right.bind (run row27919Orientation.signs 4 0x8521435097839870) = box27919_9_gram136_run0 :=
  box27919_9_gram136_run0_eq

private def box27919_9_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram136_run0 0 0 3 7 (103889522325756) false).map Grid.toRows)
private def box27919_9_gram136_left : Option (Grid 12) := box27919_9_gram136_leftRows.map Grid.ofRows
private theorem box27919_9_gram136_left_eq : splitChild? row27919Orientation.signs box27919_9_gram136_run0 0 0 3 7 (103889522325756) false = box27919_9_gram136_left := by decide +kernel

private def box27919_9_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram136_run0 0 0 3 7 (103889522325756) true).map Grid.toRows)
private def box27919_9_gram136_right : Option (Grid 12) := box27919_9_gram136_rightRows.map Grid.ofRows
private theorem box27919_9_gram136_right_eq : splitChild? row27919Orientation.signs box27919_9_gram136_run0 0 0 3 7 (103889522325756) true = box27919_9_gram136_right := by decide +kernel

private def box27919_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram136_left.bind (run row27919Orientation.signs 3 0x957397839873))).map Grid.toRows)
private def box27919_9_gram137_run0 : Option (Grid 12) := box27919_9_gram137_run0Rows.map Grid.ofRows
private theorem box27919_9_gram137_run0_eq : (box27919_9_gram136_left.bind (run row27919Orientation.signs 3 0x957397839873)) = box27919_9_gram137_run0 := by decide +kernel

private theorem box27919_9_gram137_run : box27919_9_gram136_left.bind (run row27919Orientation.signs 3 0x957397839873) = box27919_9_gram137_run0 :=
  box27919_9_gram137_run0_eq

private def box27919_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram137_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27919_9_gram137_left : Option (Grid 12) := box27919_9_gram137_leftRows.map Grid.ofRows
private theorem box27919_9_gram137_left_eq : splitChild? row27919Orientation.signs box27919_9_gram137_run0 0 0 1 7 (-80539250930689) false = box27919_9_gram137_left := by decide +kernel

private def box27919_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram137_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27919_9_gram137_right : Option (Grid 12) := box27919_9_gram137_rightRows.map Grid.ofRows
private theorem box27919_9_gram137_right_eq : splitChild? row27919Orientation.signs box27919_9_gram137_run0 0 0 1 7 (-80539250930689) true = box27919_9_gram137_right := by decide +kernel

private def box27919_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram137_left.bind (run row27919Orientation.signs 31 0x2086867363826082806276326081637163208273807361826152658260523210857382732130321061845043435021305471537143718271527132717031))).map Grid.toRows)
private def box27919_9_gram138_run0 : Option (Grid 12) := box27919_9_gram138_run0Rows.map Grid.ofRows
private theorem box27919_9_gram138_run0_eq : (box27919_9_gram137_left.bind (run row27919Orientation.signs 31 0x2086867363826082806276326081637163208273807361826152658260523210857382732130321061845043435021305471537143718271527132717031)) = box27919_9_gram138_run0 := by decide +kernel

private theorem box27919_9_gram138_run : box27919_9_gram137_left.bind (run row27919Orientation.signs 31 0x2086867363826082806276326081637163208273807361826152658260523210857382732130321061845043435021305471537143718271527132717031) = box27919_9_gram138_run0 :=
  box27919_9_gram138_run0_eq

def box27919_9_gram138 : Tree 12 := .close 31 0x2086867363826082806276326081637163208273807361826152658260523210857382732130321061845043435021305471537143718271527132717031
private theorem box27919_9_gram138_checked : box27919_9_gram138.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram137_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram138_run (by decide +kernel)

private def box27919_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram137_right.bind (run row27919Orientation.signs 22 0xb397b753b397b753b397b753b397b753b397b785b753857184714031b39794758173b7539753547153714371))).map Grid.toRows)
private def box27919_9_gram139_run0 : Option (Grid 12) := box27919_9_gram139_run0Rows.map Grid.ofRows
private theorem box27919_9_gram139_run0_eq : (box27919_9_gram137_right.bind (run row27919Orientation.signs 22 0xb397b753b397b753b397b753b397b753b397b785b753857184714031b39794758173b7539753547153714371)) = box27919_9_gram139_run0 := by decide +kernel

private theorem box27919_9_gram139_run : box27919_9_gram137_right.bind (run row27919Orientation.signs 22 0xb397b753b397b753b397b753b397b753b397b785b753857184714031b39794758173b7539753547153714371) = box27919_9_gram139_run0 :=
  box27919_9_gram139_run0_eq

private def box27919_9_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram139_run0 0 0 3 7 (98134371221196) false).map Grid.toRows)
private def box27919_9_gram139_left : Option (Grid 12) := box27919_9_gram139_leftRows.map Grid.ofRows
private theorem box27919_9_gram139_left_eq : splitChild? row27919Orientation.signs box27919_9_gram139_run0 0 0 3 7 (98134371221196) false = box27919_9_gram139_left := by decide +kernel

private def box27919_9_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram139_run0 0 0 3 7 (98134371221196) true).map Grid.toRows)
private def box27919_9_gram139_right : Option (Grid 12) := box27919_9_gram139_rightRows.map Grid.ofRows
private theorem box27919_9_gram139_right_eq : splitChild? row27919Orientation.signs box27919_9_gram139_run0 0 0 3 7 (98134371221196) true = box27919_9_gram139_right := by decide +kernel

private def box27919_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram139_left.bind (run row27919Orientation.signs 32 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a840321061a8b397529792a5a395a295a095a574a174a893b753a543a062a35261526052a79182715271a02121803210b397a395a295a574a274a1749273b753a79182715271427121803210b397a174957391739073b753a7918471827140312180b398b397b785a1949783987385738273917381738073975392535043537143717031))).map Grid.toRows)
private def box27919_9_gram140_run0 : Option (Grid 12) := box27919_9_gram140_run0Rows.map Grid.ofRows
private theorem box27919_9_gram140_run0_eq : (box27919_9_gram139_left.bind (run row27919Orientation.signs 32 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a840321061a8b397529792a5a395a295a095a574a174a893b753a543a062a35261526052a79182715271a02121803210b397a395a295a574a274a1749273b753a79182715271427121803210b397a174957391739073b753a7918471827140312180b398b397b785a1949783987385738273917381738073975392535043537143717031)) = box27919_9_gram140_run0 := by decide +kernel

private def box27919_9_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram140_run0.bind (run row27919Orientation.signs 32 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a840321061a8b397529792a5a395a295a095a574a174a893b753a543a062a35261526052a79182715271a02121803210b397a395a295a574a274a1749273b753a7918271))).map Grid.toRows)
private def box27919_9_gram140_run32 : Option (Grid 12) := box27919_9_gram140_run32Rows.map Grid.ofRows
private theorem box27919_9_gram140_run32_eq : (box27919_9_gram140_run0.bind (run row27919Orientation.signs 32 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a840321061a8b397529792a5a395a295a095a574a174a893b753a543a062a35261526052a79182715271a02121803210b397a395a295a574a274a1749273b753a7918271)) = box27919_9_gram140_run32 := by decide +kernel

private def box27919_9_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram140_run32.bind (run row27919Orientation.signs 31 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a8403210))).map Grid.toRows)
private def box27919_9_gram140_run64 : Option (Grid 12) := box27919_9_gram140_run64Rows.map Grid.ofRows
private theorem box27919_9_gram140_run64_eq : (box27919_9_gram140_run32.bind (run row27919Orientation.signs 31 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a8403210)) = box27919_9_gram140_run64 := by decide +kernel

private theorem box27919_9_gram140_run : box27919_9_gram139_left.bind (run row27919Orientation.signs 95 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a840321061a8b397529792a5a395a295a095a574a174a893b753a543a062a35261526052a79182715271a02121803210b397a395a295a574a274a1749273b753a79182715271427121803210b397a174957391739073b753a7918471827140312180b398b397b785a1949783987385738273917381738073975392535043537143717031) = box27919_9_gram140_run64 :=
  run_from_eq row27919Orientation.signs 32 63 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a840321061a8b397529792a5a395a295a095a574a174a893b753a543a062a35261526052a79182715271a02121803210b397a395a295a574a274a1749273b753a79182715271427121803210b397a174957391739073b753a7918471827140312180b398b397b785a1949783987385738273917381738073975392535043537143717031 box27919_9_gram140_run0_eq (run_from_eq row27919Orientation.signs 32 31 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a840321061a8b397529792a5a395a295a095a574a174a893b753a543a062a35261526052a79182715271a02121803210b397a395a295a574a274a1749273b753a7918271 box27919_9_gram140_run32_eq (box27919_9_gram140_run64_eq))

def box27919_9_gram140 : Tree 12 := .close 95 0xb162b1526132b281827132712130632052a960a83297b2a692a5b175a084a574a893a793a59392738073ba53b753a753a54370926182a062a352a840321061a8b397529792a5a395a295a095a574a174a893b753a543a062a35261526052a79182715271a02121803210b397a395a295a574a274a1749273b753a79182715271427121803210b397a174957391739073b753a7918471827140312180b398b397b785a1949783987385738273917381738073975392535043537143717031
private theorem box27919_9_gram140_checked : box27919_9_gram140.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram139_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram140_run (by decide +kernel)

private def box27919_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram139_right.bind (run row27919Orientation.signs 32 0xa354a593a362a2816371327163203210a8b9609721b6a395b175a5746173b753ba43618261527632a791b781b2816320321063b9b39760b5b475b175a394a194b0849573b753765365828471527140315021968021809670632076b9b398b397b097b785b47594756084978398739573857382739173817390738073b753975350435371437132717031))).map Grid.toRows)
private def box27919_9_gram141_run0 : Option (Grid 12) := box27919_9_gram141_run0Rows.map Grid.ofRows
private theorem box27919_9_gram141_run0_eq : (box27919_9_gram139_right.bind (run row27919Orientation.signs 32 0xa354a593a362a2816371327163203210a8b9609721b6a395b175a5746173b753ba43618261527632a791b781b2816320321063b9b39760b5b475b175a394a194b0849573b753765365828471527140315021968021809670632076b9b398b397b097b785b47594756084978398739573857382739173817390738073b753975350435371437132717031)) = box27919_9_gram141_run0 := by decide +kernel

private def box27919_9_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram141_run0.bind (run row27919Orientation.signs 32 0xa354a593a362a2816371327163203210a8b9609721b6a395b175a5746173b753ba43618261527632a791b781b2816320321063b9b39760b5b475b175a394a194b0849573b75376536582))).map Grid.toRows)
private def box27919_9_gram141_run32 : Option (Grid 12) := box27919_9_gram141_run32Rows.map Grid.ofRows
private theorem box27919_9_gram141_run32_eq : (box27919_9_gram141_run0.bind (run row27919Orientation.signs 32 0xa354a593a362a2816371327163203210a8b9609721b6a395b175a5746173b753ba43618261527632a791b781b2816320321063b9b39760b5b475b175a394a194b0849573b75376536582)) = box27919_9_gram141_run32 := by decide +kernel

private def box27919_9_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram141_run32.bind (run row27919Orientation.signs 5 0xa354a593a362a2816371))).map Grid.toRows)
private def box27919_9_gram141_run64 : Option (Grid 12) := box27919_9_gram141_run64Rows.map Grid.ofRows
private theorem box27919_9_gram141_run64_eq : (box27919_9_gram141_run32.bind (run row27919Orientation.signs 5 0xa354a593a362a2816371)) = box27919_9_gram141_run64 := by decide +kernel

private theorem box27919_9_gram141_run : box27919_9_gram139_right.bind (run row27919Orientation.signs 69 0xa354a593a362a2816371327163203210a8b9609721b6a395b175a5746173b753ba43618261527632a791b781b2816320321063b9b39760b5b475b175a394a194b0849573b753765365828471527140315021968021809670632076b9b398b397b097b785b47594756084978398739573857382739173817390738073b753975350435371437132717031) = box27919_9_gram141_run64 :=
  run_from_eq row27919Orientation.signs 32 37 0xa354a593a362a2816371327163203210a8b9609721b6a395b175a5746173b753ba43618261527632a791b781b2816320321063b9b39760b5b475b175a394a194b0849573b753765365828471527140315021968021809670632076b9b398b397b097b785b47594756084978398739573857382739173817390738073b753975350435371437132717031 box27919_9_gram141_run0_eq (run_from_eq row27919Orientation.signs 32 5 0xa354a593a362a2816371327163203210a8b9609721b6a395b175a5746173b753ba43618261527632a791b781b2816320321063b9b39760b5b475b175a394a194b0849573b75376536582 box27919_9_gram141_run32_eq (box27919_9_gram141_run64_eq))

def box27919_9_gram141 : Tree 12 := .close 69 0xa354a593a362a2816371327163203210a8b9609721b6a395b175a5746173b753ba43618261527632a791b781b2816320321063b9b39760b5b475b175a394a194b0849573b753765365828471527140315021968021809670632076b9b398b397b097b785b47594756084978398739573857382739173817390738073b753975350435371437132717031
private theorem box27919_9_gram141_checked : box27919_9_gram141.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram139_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram141_run (by decide +kernel)

def box27919_9_gram139 : Tree 12 := .split 22 0xb397b753b397b753b397b753b397b753b397b785b753857184714031b39794758173b7539753547153714371 3 7 (98134371221196) box27919_9_gram140 box27919_9_gram141
private theorem box27919_9_gram139_checked : box27919_9_gram139.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram137_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram139_run box27919_9_gram139_left_eq box27919_9_gram139_right_eq box27919_9_gram140_checked box27919_9_gram141_checked

def box27919_9_gram137 : Tree 12 := .split 3 0x957397839873 1 7 (-80539250930689) box27919_9_gram138 box27919_9_gram139
private theorem box27919_9_gram137_checked : box27919_9_gram137.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram136_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram137_run box27919_9_gram137_left_eq box27919_9_gram137_right_eq box27919_9_gram138_checked box27919_9_gram139_checked

private def box27919_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram136_right.bind (run row27919Orientation.signs 20 0x20868273608280626021618261522130321065828590213098738573827390738073975332717031))).map Grid.toRows)
private def box27919_9_gram142_run0 : Option (Grid 12) := box27919_9_gram142_run0Rows.map Grid.ofRows
private theorem box27919_9_gram142_run0_eq : (box27919_9_gram136_right.bind (run row27919Orientation.signs 20 0x20868273608280626021618261522130321065828590213098738573827390738073975332717031)) = box27919_9_gram142_run0 := by decide +kernel

private theorem box27919_9_gram142_run : box27919_9_gram136_right.bind (run row27919Orientation.signs 20 0x20868273608280626021618261522130321065828590213098738573827390738073975332717031) = box27919_9_gram142_run0 :=
  box27919_9_gram142_run0_eq

def box27919_9_gram142 : Tree 12 := .close 20 0x20868273608280626021618261522130321065828590213098738573827390738073975332717031
private theorem box27919_9_gram142_checked : box27919_9_gram142.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram136_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram142_run (by decide +kernel)

def box27919_9_gram136 : Tree 12 := .split 4 0x8521435097839870 3 7 (103889522325756) box27919_9_gram137 box27919_9_gram142
private theorem box27919_9_gram136_checked : box27919_9_gram136.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram134_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram136_run box27919_9_gram136_left_eq box27919_9_gram136_right_eq box27919_9_gram137_checked box27919_9_gram142_checked

def box27919_9_gram134 : Tree 12 := .split 23 0x703242813210213032102130321021303210502121303210b0959783827398402130321021738073975332717031 1 7 (-91983619744444) box27919_9_gram135 box27919_9_gram136
theorem box27919_9_gram134_checked : box27919_9_gram134.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram86_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram134_run box27919_9_gram134_left_eq box27919_9_gram134_right_eq box27919_9_gram135_checked box27919_9_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
