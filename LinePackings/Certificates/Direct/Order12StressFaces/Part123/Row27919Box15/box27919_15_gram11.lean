module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

/-! # Gram checks for row 27919 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram10_left.bind (run row27919Orientation.signs 10 0x534165b24371b2874375b17585b2b78154718271))).map Grid.toRows)
private def box27919_15_gram11_run0 : Option (Grid 12) := box27919_15_gram11_run0Rows.map Grid.ofRows
private theorem box27919_15_gram11_run0_eq : (box27919_15_gram10_left.bind (run row27919Orientation.signs 10 0x534165b24371b2874375b17585b2b78154718271)) = box27919_15_gram11_run0 := by decide +kernel

private theorem box27919_15_gram11_run : box27919_15_gram10_left.bind (run row27919Orientation.signs 10 0x534165b24371b2874375b17585b2b78154718271) = box27919_15_gram11_run0 :=
  box27919_15_gram11_run0_eq

private def box27919_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram11_run0 0 0 3 7 (40875873201484) false).map Grid.toRows)
private def box27919_15_gram11_left : Option (Grid 12) := box27919_15_gram11_leftRows.map Grid.ofRows
private theorem box27919_15_gram11_left_eq : splitChild? row27919Orientation.signs box27919_15_gram11_run0 0 0 3 7 (40875873201484) false = box27919_15_gram11_left := by decide +kernel

private def box27919_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram11_run0 0 0 3 7 (40875873201484) true).map Grid.toRows)
private def box27919_15_gram11_right : Option (Grid 12) := box27919_15_gram11_rightRows.map Grid.ofRows
private theorem box27919_15_gram11_right_eq : splitChild? row27919Orientation.signs box27919_15_gram11_run0 0 0 3 7 (40875873201484) true = box27919_15_gram11_right := by decide +kernel

private def box27919_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram11_left.bind (run row27919Orientation.signs 18 0x63b9b3525273328782b55273765353416387328782b596859475b3759873857397534371))).map Grid.toRows)
private def box27919_15_gram12_run0 : Option (Grid 12) := box27919_15_gram12_run0Rows.map Grid.ofRows
private theorem box27919_15_gram12_run0_eq : (box27919_15_gram11_left.bind (run row27919Orientation.signs 18 0x63b9b3525273328782b55273765353416387328782b596859475b3759873857397534371)) = box27919_15_gram12_run0 := by decide +kernel

private theorem box27919_15_gram12_run : box27919_15_gram11_left.bind (run row27919Orientation.signs 18 0x63b9b3525273328782b55273765353416387328782b596859475b3759873857397534371) = box27919_15_gram12_run0 :=
  box27919_15_gram12_run0_eq

private def box27919_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram12_run0 0 0 1 7 (-103826710374963) false).map Grid.toRows)
private def box27919_15_gram12_left : Option (Grid 12) := box27919_15_gram12_leftRows.map Grid.ofRows
private theorem box27919_15_gram12_left_eq : splitChild? row27919Orientation.signs box27919_15_gram12_run0 0 0 1 7 (-103826710374963) false = box27919_15_gram12_left := by decide +kernel

private def box27919_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram12_run0 0 0 1 7 (-103826710374963) true).map Grid.toRows)
private def box27919_15_gram12_right : Option (Grid 12) := box27919_15_gram12_rightRows.map Grid.ofRows
private theorem box27919_15_gram12_right_eq : splitChild? row27919Orientation.signs box27919_15_gram12_run0 0 0 1 7 (-103826710374963) true = box27919_15_gram12_right := by decide +kernel

private def box27919_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram12_left.bind (run row27919Orientation.signs 32 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a1747683967385735273917390736073507384639753925360b2b052a7915341a04150414231403163b964a943b863873287218792b682b5b084a174768396735273b352a79163b96387b287328782b5b475b375a19476839673857384735273917397539453b75153414031327063b943b8b3876387b475b17596738073b352b7815471437182713271b7517031))).map Grid.toRows)
private def box27919_15_gram13_run0 : Option (Grid 12) := box27919_15_gram13_run0Rows.map Grid.ofRows
private theorem box27919_15_gram13_run0_eq : (box27919_15_gram12_left.bind (run row27919Orientation.signs 32 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a1747683967385735273917390736073507384639753925360b2b052a7915341a04150414231403163b964a943b863873287218792b682b5b084a174768396735273b352a79163b96387b287328782b5b475b375a19476839673857384735273917397539453b75153414031327063b943b8b3876387b475b17596738073b352b7815471437182713271b7517031)) = box27919_15_gram13_run0 := by decide +kernel

private def box27919_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram13_run0.bind (run row27919Orientation.signs 32 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a1747683967385735273917390736073507384639753925360b2b052a7915341a04150414231403163b964a943b863873287218792b682b5b084a174768396735273b352a79163b96387b2873287))).map Grid.toRows)
private def box27919_15_gram13_run32 : Option (Grid 12) := box27919_15_gram13_run32Rows.map Grid.ofRows
private theorem box27919_15_gram13_run32_eq : (box27919_15_gram13_run0.bind (run row27919Orientation.signs 32 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a1747683967385735273917390736073507384639753925360b2b052a7915341a04150414231403163b964a943b863873287218792b682b5b084a174768396735273b352a79163b96387b2873287)) = box27919_15_gram13_run32 := by decide +kernel

private def box27919_15_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram13_run32.bind (run row27919Orientation.signs 32 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a174768396738573527391739073))).map Grid.toRows)
private def box27919_15_gram13_run64 : Option (Grid 12) := box27919_15_gram13_run64Rows.map Grid.ofRows
private theorem box27919_15_gram13_run64_eq : (box27919_15_gram13_run32.bind (run row27919Orientation.signs 32 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a174768396738573527391739073)) = box27919_15_gram13_run64 := by decide +kernel

private theorem box27919_15_gram13_run : box27919_15_gram12_left.bind (run row27919Orientation.signs 96 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a1747683967385735273917390736073507384639753925360b2b052a7915341a04150414231403163b964a943b863873287218792b682b5b084a174768396735273b352a79163b96387b287328782b5b475b375a19476839673857384735273917397539453b75153414031327063b943b8b3876387b475b17596738073b352b7815471437182713271b7517031) = box27919_15_gram13_run64 :=
  run_from_eq row27919Orientation.signs 32 64 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a1747683967385735273917390736073507384639753925360b2b052a7915341a04150414231403163b964a943b863873287218792b682b5b084a174768396735273b352a79163b96387b287328782b5b475b375a19476839673857384735273917397539453b75153414031327063b943b8b3876387b475b17596738073b352b7815471437182713271b7517031 box27919_15_gram13_run0_eq (run_from_eq row27919Orientation.signs 32 32 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a1747683967385735273917390736073507384639753925360b2b052a7915341a04150414231403163b964a943b863873287218792b682b5b084a174768396735273b352a79163b96387b2873287 box27919_15_gram13_run32_eq (box27919_15_gram13_run64_eq))

def box27919_15_gram13 : Tree 12 := .close 96 0x94b0b4a094a0ba9090a4b0848463b092a062a29194b0213063b932b964a96387328792a682b5a295a095b375b084a574a274a1747683967385735273917390736073507384639753925360b2b052a7915341a04150414231403163b964a943b863873287218792b682b5b084a174768396735273b352a79163b96387b287328782b5b475b375a19476839673857384735273917397539453b75153414031327063b943b8b3876387b475b17596738073b352b7815471437182713271b7517031
private theorem box27919_15_gram13_checked : box27919_15_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram13_run (by decide +kernel)

private def box27919_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram12_right.bind (run row27919Orientation.signs 20 0x63b96387b4759673b352b052b751503163b9b375b1755273b7815341403132708173547143717031))).map Grid.toRows)
private def box27919_15_gram14_run0 : Option (Grid 12) := box27919_15_gram14_run0Rows.map Grid.ofRows
private theorem box27919_15_gram14_run0_eq : (box27919_15_gram12_right.bind (run row27919Orientation.signs 20 0x63b96387b4759673b352b052b751503163b9b375b1755273b7815341403132708173547143717031)) = box27919_15_gram14_run0 := by decide +kernel

private theorem box27919_15_gram14_run : box27919_15_gram12_right.bind (run row27919Orientation.signs 20 0x63b96387b4759673b352b052b751503163b9b375b1755273b7815341403132708173547143717031) = box27919_15_gram14_run0 :=
  box27919_15_gram14_run0_eq

private def box27919_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram14_run0 0 0 3 7 (35376122577543) false).map Grid.toRows)
private def box27919_15_gram14_left : Option (Grid 12) := box27919_15_gram14_leftRows.map Grid.ofRows
private theorem box27919_15_gram14_left_eq : splitChild? row27919Orientation.signs box27919_15_gram14_run0 0 0 3 7 (35376122577543) false = box27919_15_gram14_left := by decide +kernel

private def box27919_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram14_run0 0 0 3 7 (35376122577543) true).map Grid.toRows)
private def box27919_15_gram14_right : Option (Grid 12) := box27919_15_gram14_rightRows.map Grid.ofRows
private theorem box27919_15_gram14_right_eq : splitChild? row27919Orientation.signs box27919_15_gram14_run0 0 0 3 7 (35376122577543) true = box27919_15_gram14_right := by decide +kernel

private def box27919_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram14_left.bind (run row27919Orientation.signs 32 0xa174a764a754a793a593a193768395b291b2a362a291534192b021b0213063b932b964a943b86387b287328792a6a27682b5b475b375b175a194b084a57476839673827352739253b352b0527632a791b781b751403194b063b96387328782b5b475b375b175a194b084b783768396738573847352739173817390738073507397539453437170313270))).map Grid.toRows)
private def box27919_15_gram15_run0 : Option (Grid 12) := box27919_15_gram15_run0Rows.map Grid.ofRows
private theorem box27919_15_gram15_run0_eq : (box27919_15_gram14_left.bind (run row27919Orientation.signs 32 0xa174a764a754a793a593a193768395b291b2a362a291534192b021b0213063b932b964a943b86387b287328792a6a27682b5b475b375b175a194b084a57476839673827352739253b352b0527632a791b781b751403194b063b96387328782b5b475b375b175a194b084b783768396738573847352739173817390738073507397539453437170313270)) = box27919_15_gram15_run0 := by decide +kernel

private def box27919_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram15_run0.bind (run row27919Orientation.signs 32 0xa174a764a754a793a593a193768395b291b2a362a291534192b021b0213063b932b964a943b86387b287328792a6a27682b5b475b375b175a194b084a57476839673827352739253b352))).map Grid.toRows)
private def box27919_15_gram15_run32 : Option (Grid 12) := box27919_15_gram15_run32Rows.map Grid.ofRows
private theorem box27919_15_gram15_run32_eq : (box27919_15_gram15_run0.bind (run row27919Orientation.signs 32 0xa174a764a754a793a593a193768395b291b2a362a291534192b021b0213063b932b964a943b86387b287328792a6a27682b5b475b375b175a194b084a57476839673827352739253b352)) = box27919_15_gram15_run32 := by decide +kernel

private def box27919_15_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram15_run32.bind (run row27919Orientation.signs 5 0xa174a764a754a793a593))).map Grid.toRows)
private def box27919_15_gram15_run64 : Option (Grid 12) := box27919_15_gram15_run64Rows.map Grid.ofRows
private theorem box27919_15_gram15_run64_eq : (box27919_15_gram15_run32.bind (run row27919Orientation.signs 5 0xa174a764a754a793a593)) = box27919_15_gram15_run64 := by decide +kernel

private theorem box27919_15_gram15_run : box27919_15_gram14_left.bind (run row27919Orientation.signs 69 0xa174a764a754a793a593a193768395b291b2a362a291534192b021b0213063b932b964a943b86387b287328792a6a27682b5b475b375b175a194b084a57476839673827352739253b352b0527632a791b781b751403194b063b96387328782b5b475b375b175a194b084b783768396738573847352739173817390738073507397539453437170313270) = box27919_15_gram15_run64 :=
  run_from_eq row27919Orientation.signs 32 37 0xa174a764a754a793a593a193768395b291b2a362a291534192b021b0213063b932b964a943b86387b287328792a6a27682b5b475b375b175a194b084a57476839673827352739253b352b0527632a791b781b751403194b063b96387328782b5b475b375b175a194b084b783768396738573847352739173817390738073507397539453437170313270 box27919_15_gram15_run0_eq (run_from_eq row27919Orientation.signs 32 5 0xa174a764a754a793a593a193768395b291b2a362a291534192b021b0213063b932b964a943b86387b287328792a6a27682b5b475b375b175a194b084a57476839673827352739253b352 box27919_15_gram15_run32_eq (box27919_15_gram15_run64_eq))

def box27919_15_gram15 : Tree 12 := .close 69 0xa174a764a754a793a593a193768395b291b2a362a291534192b021b0213063b932b964a943b86387b287328792a6a27682b5b475b375b175a194b084a57476839673827352739253b352b0527632a791b781b751403194b063b96387328782b5b475b375b175a194b084b783768396738573847352739173817390738073507397539453437170313270
private theorem box27919_15_gram15_checked : box27919_15_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram15_run (by decide +kernel)

private def box27919_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram14_right.bind (run row27919Orientation.signs 32 0x917494a0a095a574a062a791a291a041a174607360b27632a79163b992b6a194b084925394b0b287b475b375b084967352739173217390739753b052b7818471827153414031327081738073507343717031))).map Grid.toRows)
private def box27919_15_gram16_run0 : Option (Grid 12) := box27919_15_gram16_run0Rows.map Grid.ofRows
private theorem box27919_15_gram16_run0_eq : (box27919_15_gram14_right.bind (run row27919Orientation.signs 32 0x917494a0a095a574a062a791a291a041a174607360b27632a79163b992b6a194b084925394b0b287b475b375b084967352739173217390739753b052b7818471827153414031327081738073507343717031)) = box27919_15_gram16_run0 := by decide +kernel

private def box27919_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram16_run0.bind (run row27919Orientation.signs 9 0x917494a0a095a574a062a791a291a041a174))).map Grid.toRows)
private def box27919_15_gram16_run32 : Option (Grid 12) := box27919_15_gram16_run32Rows.map Grid.ofRows
private theorem box27919_15_gram16_run32_eq : (box27919_15_gram16_run0.bind (run row27919Orientation.signs 9 0x917494a0a095a574a062a791a291a041a174)) = box27919_15_gram16_run32 := by decide +kernel

private theorem box27919_15_gram16_run : box27919_15_gram14_right.bind (run row27919Orientation.signs 41 0x917494a0a095a574a062a791a291a041a174607360b27632a79163b992b6a194b084925394b0b287b475b375b084967352739173217390739753b052b7818471827153414031327081738073507343717031) = box27919_15_gram16_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0x917494a0a095a574a062a791a291a041a174607360b27632a79163b992b6a194b084925394b0b287b475b375b084967352739173217390739753b052b7818471827153414031327081738073507343717031 box27919_15_gram16_run0_eq (box27919_15_gram16_run32_eq)

def box27919_15_gram16 : Tree 12 := .close 41 0x917494a0a095a574a062a791a291a041a174607360b27632a79163b992b6a194b084925394b0b287b475b375b084967352739173217390739753b052b7818471827153414031327081738073507343717031
private theorem box27919_15_gram16_checked : box27919_15_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram16_run (by decide +kernel)

def box27919_15_gram14 : Tree 12 := .split 20 0x63b96387b4759673b352b052b751503163b9b375b1755273b7815341403132708173547143717031 3 7 (35376122577543) box27919_15_gram15 box27919_15_gram16
private theorem box27919_15_gram14_checked : box27919_15_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram14_run box27919_15_gram14_left_eq box27919_15_gram14_right_eq box27919_15_gram15_checked box27919_15_gram16_checked

def box27919_15_gram12 : Tree 12 := .split 18 0x63b9b3525273328782b55273765353416387328782b596859475b3759873857397534371 1 7 (-103826710374963) box27919_15_gram13 box27919_15_gram14
private theorem box27919_15_gram12_checked : box27919_15_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram12_run box27919_15_gram12_left_eq box27919_15_gram12_right_eq box27919_15_gram13_checked box27919_15_gram14_checked

private def box27919_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram11_right.bind (run row27919Orientation.signs 1 0x6152))).map Grid.toRows)
private def box27919_15_gram17_run0 : Option (Grid 12) := box27919_15_gram17_run0Rows.map Grid.ofRows
private theorem box27919_15_gram17_run0_eq : (box27919_15_gram11_right.bind (run row27919Orientation.signs 1 0x6152)) = box27919_15_gram17_run0 := by decide +kernel

private theorem box27919_15_gram17_run : box27919_15_gram11_right.bind (run row27919Orientation.signs 1 0x6152) = box27919_15_gram17_run0 :=
  box27919_15_gram17_run0_eq

private def box27919_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram17_run0 0 0 1 7 (-103826710374963) false).map Grid.toRows)
private def box27919_15_gram17_left : Option (Grid 12) := box27919_15_gram17_leftRows.map Grid.ofRows
private theorem box27919_15_gram17_left_eq : splitChild? row27919Orientation.signs box27919_15_gram17_run0 0 0 1 7 (-103826710374963) false = box27919_15_gram17_left := by decide +kernel

private def box27919_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram17_run0 0 0 1 7 (-103826710374963) true).map Grid.toRows)
private def box27919_15_gram17_right : Option (Grid 12) := box27919_15_gram17_rightRows.map Grid.ofRows
private theorem box27919_15_gram17_right_eq : splitChild? row27919Orientation.signs box27919_15_gram17_run0 0 0 1 7 (-103826710374963) true = box27919_15_gram17_right := by decide +kernel

private def box27919_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram17_left.bind (run row27919Orientation.signs 32 0x63b963877683967363b9638796737681847163b9638792b68173965376b265b2b352615263b96387b287528782b5b475b37581758573975376b1b7515341403196b76187b175975385b2b781768154715371437182713271b751))).map Grid.toRows)
private def box27919_15_gram18_run0 : Option (Grid 12) := box27919_15_gram18_run0Rows.map Grid.ofRows
private theorem box27919_15_gram18_run0_eq : (box27919_15_gram17_left.bind (run row27919Orientation.signs 32 0x63b963877683967363b9638796737681847163b9638792b68173965376b265b2b352615263b96387b287528782b5b475b37581758573975376b1b7515341403196b76187b175975385b2b781768154715371437182713271b751)) = box27919_15_gram18_run0 := by decide +kernel

private def box27919_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram18_run0.bind (run row27919Orientation.signs 13 0x63b963877683967363b9638796737681847163b9638792b68173))).map Grid.toRows)
private def box27919_15_gram18_run32 : Option (Grid 12) := box27919_15_gram18_run32Rows.map Grid.ofRows
private theorem box27919_15_gram18_run32_eq : (box27919_15_gram18_run0.bind (run row27919Orientation.signs 13 0x63b963877683967363b9638796737681847163b9638792b68173)) = box27919_15_gram18_run32 := by decide +kernel

private theorem box27919_15_gram18_run : box27919_15_gram17_left.bind (run row27919Orientation.signs 45 0x63b963877683967363b9638796737681847163b9638792b68173965376b265b2b352615263b96387b287528782b5b475b37581758573975376b1b7515341403196b76187b175975385b2b781768154715371437182713271b751) = box27919_15_gram18_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x63b963877683967363b9638796737681847163b9638792b68173965376b265b2b352615263b96387b287528782b5b475b37581758573975376b1b7515341403196b76187b175975385b2b781768154715371437182713271b751 box27919_15_gram18_run0_eq (box27919_15_gram18_run32_eq)

private def box27919_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram18_run32 0 0 3 7 (46375623825425) false).map Grid.toRows)
private def box27919_15_gram18_left : Option (Grid 12) := box27919_15_gram18_leftRows.map Grid.ofRows
private theorem box27919_15_gram18_left_eq : splitChild? row27919Orientation.signs box27919_15_gram18_run32 0 0 3 7 (46375623825425) false = box27919_15_gram18_left := by decide +kernel

private def box27919_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram18_run32 0 0 3 7 (46375623825425) true).map Grid.toRows)
private def box27919_15_gram18_right : Option (Grid 12) := box27919_15_gram18_rightRows.map Grid.ofRows
private theorem box27919_15_gram18_right_eq : splitChild? row27919Orientation.signs box27919_15_gram18_run32 0 0 3 7 (46375623825425) true = box27919_15_gram18_right := by decide +kernel

private def box27919_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram18_left.bind (run row27919Orientation.signs 32 0x90a490839873a062a2b1974194b0b4a094a0ba90ba40a095a574a174908360739853a062b0527632a791a291a041213063b9a1749873967385739173607350739753925360b2b3527632a79153414031327063b96387528782b5b375a194b084768396738573917380739753945343717031))).map Grid.toRows)
private def box27919_15_gram19_run0 : Option (Grid 12) := box27919_15_gram19_run0Rows.map Grid.ofRows
private theorem box27919_15_gram19_run0_eq : (box27919_15_gram18_left.bind (run row27919Orientation.signs 32 0x90a490839873a062a2b1974194b0b4a094a0ba90ba40a095a574a174908360739853a062b0527632a791a291a041213063b9a1749873967385739173607350739753925360b2b3527632a79153414031327063b96387528782b5b375a194b084768396738573917380739753945343717031)) = box27919_15_gram19_run0 := by decide +kernel

private def box27919_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram19_run0.bind (run row27919Orientation.signs 25 0x90a490839873a062a2b1974194b0b4a094a0ba90ba40a095a574a174908360739853a062b0527632a791a291a041213063b9))).map Grid.toRows)
private def box27919_15_gram19_run32 : Option (Grid 12) := box27919_15_gram19_run32Rows.map Grid.ofRows
private theorem box27919_15_gram19_run32_eq : (box27919_15_gram19_run0.bind (run row27919Orientation.signs 25 0x90a490839873a062a2b1974194b0b4a094a0ba90ba40a095a574a174908360739853a062b0527632a791a291a041213063b9)) = box27919_15_gram19_run32 := by decide +kernel

private theorem box27919_15_gram19_run : box27919_15_gram18_left.bind (run row27919Orientation.signs 57 0x90a490839873a062a2b1974194b0b4a094a0ba90ba40a095a574a174908360739853a062b0527632a791a291a041213063b9a1749873967385739173607350739753925360b2b3527632a79153414031327063b96387528782b5b375a194b084768396738573917380739753945343717031) = box27919_15_gram19_run32 :=
  run_from_eq row27919Orientation.signs 32 25 0x90a490839873a062a2b1974194b0b4a094a0ba90ba40a095a574a174908360739853a062b0527632a791a291a041213063b9a1749873967385739173607350739753925360b2b3527632a79153414031327063b96387528782b5b375a194b084768396738573917380739753945343717031 box27919_15_gram19_run0_eq (box27919_15_gram19_run32_eq)

def box27919_15_gram19 : Tree 12 := .close 57 0x90a490839873a062a2b1974194b0b4a094a0ba90ba40a095a574a174908360739853a062b0527632a791a291a041213063b9a1749873967385739173607350739753925360b2b3527632a79153414031327063b96387528782b5b375a194b084768396738573917380739753945343717031
private theorem box27919_15_gram19_checked : box27919_15_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram19_run (by decide +kernel)

private def box27919_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram18_right.bind (run row27919Orientation.signs 32 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a041502192a6a295a574a17496736073925360b2a791a291637021303210b084a174607360b27632a7912130321063b9b475b084a17496739253b352b0527632a791213063b96387b287528782b5b785b375a194987396738573917390735073985397539453b3527632b481847153414031327063b99673857381738073437132717031))).map Grid.toRows)
private def box27919_15_gram20_run0 : Option (Grid 12) := box27919_15_gram20_run0Rows.map Grid.ofRows
private theorem box27919_15_gram20_run0_eq : (box27919_15_gram18_right.bind (run row27919Orientation.signs 32 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a041502192a6a295a574a17496736073925360b2a791a291637021303210b084a174607360b27632a7912130321063b9b475b084a17496739253b352b0527632a791213063b96387b287528782b5b785b375a194987396738573917390735073985397539453b3527632b481847153414031327063b99673857381738073437132717031)) = box27919_15_gram20_run0 := by decide +kernel

private def box27919_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram20_run0.bind (run row27919Orientation.signs 32 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a041502192a6a295a574a17496736073925360b2a791a291637021303210b084a174607360b27632a7912130321063b9b475b084a17496739253b352b0527632a7912130))).map Grid.toRows)
private def box27919_15_gram20_run32 : Option (Grid 12) := box27919_15_gram20_run32Rows.map Grid.ofRows
private theorem box27919_15_gram20_run32_eq : (box27919_15_gram20_run0.bind (run row27919Orientation.signs 32 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a041502192a6a295a574a17496736073925360b2a791a291637021303210b084a174607360b27632a7912130321063b9b475b084a17496739253b352b0527632a7912130)) = box27919_15_gram20_run32 := by decide +kernel

private def box27919_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram20_run32.bind (run row27919Orientation.signs 29 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a0415021))).map Grid.toRows)
private def box27919_15_gram20_run64 : Option (Grid 12) := box27919_15_gram20_run64Rows.map Grid.ofRows
private theorem box27919_15_gram20_run64_eq : (box27919_15_gram20_run32.bind (run row27919Orientation.signs 29 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a0415021)) = box27919_15_gram20_run64 := by decide +kernel

private theorem box27919_15_gram20_run : box27919_15_gram18_right.bind (run row27919Orientation.signs 93 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a041502192a6a295a574a17496736073925360b2a791a291637021303210b084a174607360b27632a7912130321063b9b475b084a17496739253b352b0527632a791213063b96387b287528782b5b785b375a194987396738573917390735073985397539453b3527632b481847153414031327063b99673857381738073437132717031) = box27919_15_gram20_run64 :=
  run_from_eq row27919Orientation.signs 32 61 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a041502192a6a295a574a17496736073925360b2a791a291637021303210b084a174607360b27632a7912130321063b9b475b084a17496739253b352b0527632a791213063b96387b287528782b5b785b375a194987396738573917390735073985397539453b3527632b481847153414031327063b99673857381738073437132717031 box27919_15_gram20_run0_eq (run_from_eq row27919Orientation.signs 32 29 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a041502192a6a295a574a17496736073925360b2a791a291637021303210b084a174607360b27632a7912130321063b9b475b084a17496739253b352b0527632a7912130 box27919_15_gram20_run32_eq (box27919_15_gram20_run64_eq))

def box27919_15_gram20 : Tree 12 := .close 93 0x945395b2b2a194a0ba90213032b9b2a692a5a295a574a174a062a2b1ba90a790a590ba40a74092a6a084a174a062a891a791a291a841a041502192a6a295a574a17496736073925360b2a791a291637021303210b084a174607360b27632a7912130321063b9b475b084a17496739253b352b0527632a791213063b96387b287528782b5b785b375a194987396738573917390735073985397539453b3527632b481847153414031327063b99673857381738073437132717031
private theorem box27919_15_gram20_checked : box27919_15_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram20_run (by decide +kernel)

def box27919_15_gram18 : Tree 12 := .split 45 0x63b963877683967363b9638796737681847163b9638792b68173965376b265b2b352615263b96387b287528782b5b475b37581758573975376b1b7515341403196b76187b175975385b2b781768154715371437182713271b751 3 7 (46375623825425) box27919_15_gram19 box27919_15_gram20
private theorem box27919_15_gram18_checked : box27919_15_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram18_run box27919_15_gram18_left_eq box27919_15_gram18_right_eq box27919_15_gram19_checked box27919_15_gram20_checked

private def box27919_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram17_right.bind (run row27919Orientation.signs 10 0x96b7b3759753b3525341768154714371b7517031))).map Grid.toRows)
private def box27919_15_gram21_run0 : Option (Grid 12) := box27919_15_gram21_run0Rows.map Grid.ofRows
private theorem box27919_15_gram21_run0_eq : (box27919_15_gram17_right.bind (run row27919Orientation.signs 10 0x96b7b3759753b3525341768154714371b7517031)) = box27919_15_gram21_run0 := by decide +kernel

private theorem box27919_15_gram21_run : box27919_15_gram17_right.bind (run row27919Orientation.signs 10 0x96b7b3759753b3525341768154714371b7517031) = box27919_15_gram21_run0 :=
  box27919_15_gram21_run0_eq

private def box27919_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram21_run0 0 0 3 7 (46375623825425) false).map Grid.toRows)
private def box27919_15_gram21_left : Option (Grid 12) := box27919_15_gram21_leftRows.map Grid.ofRows
private theorem box27919_15_gram21_left_eq : splitChild? row27919Orientation.signs box27919_15_gram21_run0 0 0 3 7 (46375623825425) false = box27919_15_gram21_left := by decide +kernel

private def box27919_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram21_run0 0 0 3 7 (46375623825425) true).map Grid.toRows)
private def box27919_15_gram21_right : Option (Grid 12) := box27919_15_gram21_rightRows.map Grid.ofRows
private theorem box27919_15_gram21_right_eq : splitChild? row27919Orientation.signs box27919_15_gram21_run0 0 0 3 7 (46375623825425) true = box27919_15_gram21_right := by decide +kernel

private def box27919_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram21_left.bind (run row27919Orientation.signs 32 0xb0a4b0949073a062a2b19741b4a094a0ba90a174a062a791a291a091a04192a6a274a174a791a174a7919670a174607360b2a791a194b084763294b063b9b475b08496739253b352b0527632427063b9b287528782b5b785b475b375b175908398739673857391732173507398539753b781b48184718271534142314031327063b96387b7858573817321738073437170313270))).map Grid.toRows)
private def box27919_15_gram22_run0 : Option (Grid 12) := box27919_15_gram22_run0Rows.map Grid.ofRows
private theorem box27919_15_gram22_run0_eq : (box27919_15_gram21_left.bind (run row27919Orientation.signs 32 0xb0a4b0949073a062a2b19741b4a094a0ba90a174a062a791a291a091a04192a6a274a174a791a174a7919670a174607360b2a791a194b084763294b063b9b475b08496739253b352b0527632427063b9b287528782b5b785b475b375b175908398739673857391732173507398539753b781b48184718271534142314031327063b96387b7858573817321738073437170313270)) = box27919_15_gram22_run0 := by decide +kernel

private def box27919_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram22_run0.bind (run row27919Orientation.signs 32 0xb0a4b0949073a062a2b19741b4a094a0ba90a174a062a791a291a091a04192a6a274a174a791a174a7919670a174607360b2a791a194b084763294b063b9b475b08496739253b352b0527632427063b9b2875287))).map Grid.toRows)
private def box27919_15_gram22_run32 : Option (Grid 12) := box27919_15_gram22_run32Rows.map Grid.ofRows
private theorem box27919_15_gram22_run32_eq : (box27919_15_gram22_run0.bind (run row27919Orientation.signs 32 0xb0a4b0949073a062a2b19741b4a094a0ba90a174a062a791a291a091a04192a6a274a174a791a174a7919670a174607360b2a791a194b084763294b063b9b475b08496739253b352b0527632427063b9b2875287)) = box27919_15_gram22_run32 := by decide +kernel

private def box27919_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram22_run32.bind (run row27919Orientation.signs 10 0xb0a4b0949073a062a2b19741b4a094a0ba90a174))).map Grid.toRows)
private def box27919_15_gram22_run64 : Option (Grid 12) := box27919_15_gram22_run64Rows.map Grid.ofRows
private theorem box27919_15_gram22_run64_eq : (box27919_15_gram22_run32.bind (run row27919Orientation.signs 10 0xb0a4b0949073a062a2b19741b4a094a0ba90a174)) = box27919_15_gram22_run64 := by decide +kernel

private theorem box27919_15_gram22_run : box27919_15_gram21_left.bind (run row27919Orientation.signs 74 0xb0a4b0949073a062a2b19741b4a094a0ba90a174a062a791a291a091a04192a6a274a174a791a174a7919670a174607360b2a791a194b084763294b063b9b475b08496739253b352b0527632427063b9b287528782b5b785b475b375b175908398739673857391732173507398539753b781b48184718271534142314031327063b96387b7858573817321738073437170313270) = box27919_15_gram22_run64 :=
  run_from_eq row27919Orientation.signs 32 42 0xb0a4b0949073a062a2b19741b4a094a0ba90a174a062a791a291a091a04192a6a274a174a791a174a7919670a174607360b2a791a194b084763294b063b9b475b08496739253b352b0527632427063b9b287528782b5b785b475b375b175908398739673857391732173507398539753b781b48184718271534142314031327063b96387b7858573817321738073437170313270 box27919_15_gram22_run0_eq (run_from_eq row27919Orientation.signs 32 10 0xb0a4b0949073a062a2b19741b4a094a0ba90a174a062a791a291a091a04192a6a274a174a791a174a7919670a174607360b2a791a194b084763294b063b9b475b08496739253b352b0527632427063b9b2875287 box27919_15_gram22_run32_eq (box27919_15_gram22_run64_eq))

def box27919_15_gram22 : Tree 12 := .close 74 0xb0a4b0949073a062a2b19741b4a094a0ba90a174a062a791a291a091a04192a6a274a174a791a174a7919670a174607360b2a791a194b084763294b063b9b475b08496739253b352b0527632427063b9b287528782b5b785b475b375b175908398739673857391732173507398539753b781b48184718271534142314031327063b96387b7858573817321738073437170313270
private theorem box27919_15_gram22_checked : box27919_15_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram22_run (by decide +kernel)

private def box27919_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram21_right.bind (run row27919Orientation.signs 32 0x9670607360b2b084763263b9b4759673763263b9b37590839873967398539753b352534142314031327063b963875287b7858573817321738073b3524371327170313270))).map Grid.toRows)
private def box27919_15_gram23_run0 : Option (Grid 12) := box27919_15_gram23_run0Rows.map Grid.ofRows
private theorem box27919_15_gram23_run0_eq : (box27919_15_gram21_right.bind (run row27919Orientation.signs 32 0x9670607360b2b084763263b9b4759673763263b9b37590839873967398539753b352534142314031327063b963875287b7858573817321738073b3524371327170313270)) = box27919_15_gram23_run0 := by decide +kernel

private def box27919_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram23_run0.bind (run row27919Orientation.signs 2 0x96706073))).map Grid.toRows)
private def box27919_15_gram23_run32 : Option (Grid 12) := box27919_15_gram23_run32Rows.map Grid.ofRows
private theorem box27919_15_gram23_run32_eq : (box27919_15_gram23_run0.bind (run row27919Orientation.signs 2 0x96706073)) = box27919_15_gram23_run32 := by decide +kernel

private theorem box27919_15_gram23_run : box27919_15_gram21_right.bind (run row27919Orientation.signs 34 0x9670607360b2b084763263b9b4759673763263b9b37590839873967398539753b352534142314031327063b963875287b7858573817321738073b3524371327170313270) = box27919_15_gram23_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x9670607360b2b084763263b9b4759673763263b9b37590839873967398539753b352534142314031327063b963875287b7858573817321738073b3524371327170313270 box27919_15_gram23_run0_eq (box27919_15_gram23_run32_eq)

private def box27919_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram23_run32 0 0 1 7 (-98544543344866) false).map Grid.toRows)
private def box27919_15_gram23_left : Option (Grid 12) := box27919_15_gram23_leftRows.map Grid.ofRows
private theorem box27919_15_gram23_left_eq : splitChild? row27919Orientation.signs box27919_15_gram23_run32 0 0 1 7 (-98544543344866) false = box27919_15_gram23_left := by decide +kernel

private def box27919_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram23_run32 0 0 1 7 (-98544543344866) true).map Grid.toRows)
private def box27919_15_gram23_right : Option (Grid 12) := box27919_15_gram23_rightRows.map Grid.ofRows
private theorem box27919_15_gram23_right_eq : splitChild? row27919Orientation.signs box27919_15_gram23_run32 0 0 1 7 (-98544543344866) true = box27919_15_gram23_right := by decide +kernel

private def box27919_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram23_left.bind (run row27919Orientation.signs 32 0x94a0a062a29192a6a295a574a274a1749083987391732173607397539453925360b27632a79153414231403196706370327063b960b9b2875287b375a194b08485738273917380739453b7818471547153714371827132717031))).map Grid.toRows)
private def box27919_15_gram24_run0 : Option (Grid 12) := box27919_15_gram24_run0Rows.map Grid.ofRows
private theorem box27919_15_gram24_run0_eq : (box27919_15_gram23_left.bind (run row27919Orientation.signs 32 0x94a0a062a29192a6a295a574a274a1749083987391732173607397539453925360b27632a79153414231403196706370327063b960b9b2875287b375a194b08485738273917380739453b7818471547153714371827132717031)) = box27919_15_gram24_run0 := by decide +kernel

private def box27919_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram24_run0.bind (run row27919Orientation.signs 13 0x94a0a062a29192a6a295a574a274a17490839873917321736073))).map Grid.toRows)
private def box27919_15_gram24_run32 : Option (Grid 12) := box27919_15_gram24_run32Rows.map Grid.ofRows
private theorem box27919_15_gram24_run32_eq : (box27919_15_gram24_run0.bind (run row27919Orientation.signs 13 0x94a0a062a29192a6a295a574a274a17490839873917321736073)) = box27919_15_gram24_run32 := by decide +kernel

private theorem box27919_15_gram24_run : box27919_15_gram23_left.bind (run row27919Orientation.signs 45 0x94a0a062a29192a6a295a574a274a1749083987391732173607397539453925360b27632a79153414231403196706370327063b960b9b2875287b375a194b08485738273917380739453b7818471547153714371827132717031) = box27919_15_gram24_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x94a0a062a29192a6a295a574a274a1749083987391732173607397539453925360b27632a79153414231403196706370327063b960b9b2875287b375a194b08485738273917380739453b7818471547153714371827132717031 box27919_15_gram24_run0_eq (box27919_15_gram24_run32_eq)

def box27919_15_gram24 : Tree 12 := .close 45 0x94a0a062a29192a6a295a574a274a1749083987391732173607397539453925360b27632a79153414231403196706370327063b960b9b2875287b375a194b08485738273917380739453b7818471547153714371827132717031
private theorem box27919_15_gram24_checked : box27919_15_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram24_run (by decide +kernel)

private def box27919_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram23_right.bind (run row27919Orientation.signs 32 0x94b0b4a094a0ba90a095b475b084b092a062a291b29060b992a6a295b785b475b084a574a274a17490839873967385739173217350739753925360b27632a791b78184715341403163704270327063b960b9b475a194b08491738173807394538471547143717031))).map Grid.toRows)
private def box27919_15_gram25_run0 : Option (Grid 12) := box27919_15_gram25_run0Rows.map Grid.ofRows
private theorem box27919_15_gram25_run0_eq : (box27919_15_gram23_right.bind (run row27919Orientation.signs 32 0x94b0b4a094a0ba90a095b475b084b092a062a291b29060b992a6a295b785b475b084a574a274a17490839873967385739173217350739753925360b27632a791b78184715341403163704270327063b960b9b475a194b08491738173807394538471547143717031)) = box27919_15_gram25_run0 := by decide +kernel

private def box27919_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram25_run0.bind (run row27919Orientation.signs 20 0x94b0b4a094a0ba90a095b475b084b092a062a291b29060b992a6a295b785b475b084a574a274a174))).map Grid.toRows)
private def box27919_15_gram25_run32 : Option (Grid 12) := box27919_15_gram25_run32Rows.map Grid.ofRows
private theorem box27919_15_gram25_run32_eq : (box27919_15_gram25_run0.bind (run row27919Orientation.signs 20 0x94b0b4a094a0ba90a095b475b084b092a062a291b29060b992a6a295b785b475b084a574a274a174)) = box27919_15_gram25_run32 := by decide +kernel

private theorem box27919_15_gram25_run : box27919_15_gram23_right.bind (run row27919Orientation.signs 52 0x94b0b4a094a0ba90a095b475b084b092a062a291b29060b992a6a295b785b475b084a574a274a17490839873967385739173217350739753925360b27632a791b78184715341403163704270327063b960b9b475a194b08491738173807394538471547143717031) = box27919_15_gram25_run32 :=
  run_from_eq row27919Orientation.signs 32 20 0x94b0b4a094a0ba90a095b475b084b092a062a291b29060b992a6a295b785b475b084a574a274a17490839873967385739173217350739753925360b27632a791b78184715341403163704270327063b960b9b475a194b08491738173807394538471547143717031 box27919_15_gram25_run0_eq (box27919_15_gram25_run32_eq)

def box27919_15_gram25 : Tree 12 := .close 52 0x94b0b4a094a0ba90a095b475b084b092a062a291b29060b992a6a295b785b475b084a574a274a17490839873967385739173217350739753925360b27632a791b78184715341403163704270327063b960b9b475a194b08491738173807394538471547143717031
private theorem box27919_15_gram25_checked : box27919_15_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram25_run (by decide +kernel)

def box27919_15_gram23 : Tree 12 := .split 34 0x9670607360b2b084763263b9b4759673763263b9b37590839873967398539753b352534142314031327063b963875287b7858573817321738073b3524371327170313270 1 7 (-98544543344866) box27919_15_gram24 box27919_15_gram25
private theorem box27919_15_gram23_checked : box27919_15_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram23_run box27919_15_gram23_left_eq box27919_15_gram23_right_eq box27919_15_gram24_checked box27919_15_gram25_checked

def box27919_15_gram21 : Tree 12 := .split 10 0x96b7b3759753b3525341768154714371b7517031 3 7 (46375623825425) box27919_15_gram22 box27919_15_gram23
private theorem box27919_15_gram21_checked : box27919_15_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram21_run box27919_15_gram21_left_eq box27919_15_gram21_right_eq box27919_15_gram22_checked box27919_15_gram23_checked

def box27919_15_gram17 : Tree 12 := .split 1 0x6152 1 7 (-103826710374963) box27919_15_gram18 box27919_15_gram21
private theorem box27919_15_gram17_checked : box27919_15_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram17_run box27919_15_gram17_left_eq box27919_15_gram17_right_eq box27919_15_gram18_checked box27919_15_gram21_checked

def box27919_15_gram11 : Tree 12 := .split 10 0x534165b24371b2874375b17585b2b78154718271 3 7 (40875873201484) box27919_15_gram12 box27919_15_gram17
theorem box27919_15_gram11_checked : box27919_15_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram11_run box27919_15_gram11_left_eq box27919_15_gram11_right_eq box27919_15_gram12_checked box27919_15_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
