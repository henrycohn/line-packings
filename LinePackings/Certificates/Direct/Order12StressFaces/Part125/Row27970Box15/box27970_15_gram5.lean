module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.Bounds

/-! # Gram checks for row 27970 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram4_left.bind (run row27970Orientation.signs 1 0xb781))).map Grid.toRows)
private def box27970_15_gram5_run0 : Option (Grid 12) := box27970_15_gram5_run0Rows.map Grid.ofRows
private theorem box27970_15_gram5_run0_eq : (box27970_15_gram4_left.bind (run row27970Orientation.signs 1 0xb781)) = box27970_15_gram5_run0 := by decide +kernel

private theorem box27970_15_gram5_run : box27970_15_gram4_left.bind (run row27970Orientation.signs 1 0xb781) = box27970_15_gram5_run0 :=
  box27970_15_gram5_run0_eq

private def box27970_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram5_run0 0 0 3 11 (-142265425513501) false).map Grid.toRows)
private def box27970_15_gram5_left : Option (Grid 12) := box27970_15_gram5_leftRows.map Grid.ofRows
private theorem box27970_15_gram5_left_eq : splitChild? row27970Orientation.signs box27970_15_gram5_run0 0 0 3 11 (-142265425513501) false = box27970_15_gram5_left := by decide +kernel

private def box27970_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram5_run0 0 0 3 11 (-142265425513501) true).map Grid.toRows)
private def box27970_15_gram5_right : Option (Grid 12) := box27970_15_gram5_rightRows.map Grid.ofRows
private theorem box27970_15_gram5_right_eq : splitChild? row27970Orientation.signs box27970_15_gram5_run0 0 0 3 11 (-142265425513501) true = box27970_15_gram5_right := by decide +kernel

private def box27970_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram5_left.bind (run row27970Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27970_15_gram6_run0 : Option (Grid 12) := box27970_15_gram6_run0Rows.map Grid.ofRows
private theorem box27970_15_gram6_run0_eq : (box27970_15_gram5_left.bind (run row27970Orientation.signs 2 0x809398b3)) = box27970_15_gram6_run0 := by decide +kernel

private theorem box27970_15_gram6_run : box27970_15_gram5_left.bind (run row27970Orientation.signs 2 0x809398b3) = box27970_15_gram6_run0 :=
  box27970_15_gram6_run0_eq

private def box27970_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram6_run0 0 0 1 11 (42502637882753) false).map Grid.toRows)
private def box27970_15_gram6_left : Option (Grid 12) := box27970_15_gram6_leftRows.map Grid.ofRows
private theorem box27970_15_gram6_left_eq : splitChild? row27970Orientation.signs box27970_15_gram6_run0 0 0 1 11 (42502637882753) false = box27970_15_gram6_left := by decide +kernel

private def box27970_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram6_run0 0 0 1 11 (42502637882753) true).map Grid.toRows)
private def box27970_15_gram6_right : Option (Grid 12) := box27970_15_gram6_rightRows.map Grid.ofRows
private theorem box27970_15_gram6_right_eq : splitChild? row27970Orientation.signs box27970_15_gram6_run0 0 0 1 11 (42502637882753) true = box27970_15_gram6_right := by decide +kernel

private def box27970_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram6_left.bind (run row27970Orientation.signs 32 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a553b1b451b031))).map Grid.toRows)
private def box27970_15_gram7_run0 : Option (Grid 12) := box27970_15_gram7_run0Rows.map Grid.ofRows
private theorem box27970_15_gram7_run0_eq : (box27970_15_gram6_left.bind (run row27970Orientation.signs 32 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a553b1b451b031)) = box27970_15_gram7_run0 := by decide +kernel

private theorem box27970_15_gram7_run : box27970_15_gram6_left.bind (run row27970Orientation.signs 32 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a553b1b451b031) = box27970_15_gram7_run0 :=
  box27970_15_gram7_run0_eq

private def box27970_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram7_run0 0 0 3 11 (-153504330869491) false).map Grid.toRows)
private def box27970_15_gram7_left : Option (Grid 12) := box27970_15_gram7_leftRows.map Grid.ofRows
private theorem box27970_15_gram7_left_eq : splitChild? row27970Orientation.signs box27970_15_gram7_run0 0 0 3 11 (-153504330869491) false = box27970_15_gram7_left := by decide +kernel

private def box27970_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram7_run0 0 0 3 11 (-153504330869491) true).map Grid.toRows)
private def box27970_15_gram7_right : Option (Grid 12) := box27970_15_gram7_rightRows.map Grid.ofRows
private theorem box27970_15_gram7_right_eq : splitChild? row27970Orientation.signs box27970_15_gram7_run0 0 0 3 11 (-153504330869491) true = box27970_15_gram7_right := by decide +kernel

private def box27970_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram7_left.bind (run row27970Orientation.signs 32 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b26121b0a3b9a1b661b36083ba63ba53a05360b286b1b26121b0a3b963b961b3ba63b26121b096baa3b963b961b4ba63ba5364b1b26121b096baa3b961b3ba63ba53b261a3b963b961b4ba6396b164b150b1a031a3b961b461b381939183b083ba6364b180b163b980b996a5a39563b498b365b391b361b3ba93b08353b143b1b031))).map Grid.toRows)
private def box27970_15_gram8_run0 : Option (Grid 12) := box27970_15_gram8_run0Rows.map Grid.ofRows
private theorem box27970_15_gram8_run0_eq : (box27970_15_gram7_left.bind (run row27970Orientation.signs 32 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b26121b0a3b9a1b661b36083ba63ba53a05360b286b1b26121b0a3b963b961b3ba63b26121b096baa3b963b961b4ba63ba5364b1b26121b096baa3b961b3ba63ba53b261a3b963b961b4ba6396b164b150b1a031a3b961b461b381939183b083ba6364b180b163b980b996a5a39563b498b365b391b361b3ba93b08353b143b1b031)) = box27970_15_gram8_run0 := by decide +kernel

private def box27970_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram8_run0.bind (run row27970Orientation.signs 32 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b26121b0a3b9a1b661b36083ba63ba53a05360b286b1b26121b0a3b963b961b3ba63b26121b096baa3b963b961b4ba63ba5364b1b26121b096baa3b961b3ba63ba53))).map Grid.toRows)
private def box27970_15_gram8_run32 : Option (Grid 12) := box27970_15_gram8_run32Rows.map Grid.ofRows
private theorem box27970_15_gram8_run32_eq : (box27970_15_gram8_run0.bind (run row27970Orientation.signs 32 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b26121b0a3b9a1b661b36083ba63ba53a05360b286b1b26121b0a3b963b961b3ba63b26121b096baa3b963b961b4ba63ba5364b1b26121b096baa3b961b3ba63ba53)) = box27970_15_gram8_run32 := by decide +kernel

private def box27970_15_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram8_run32.bind (run row27970Orientation.signs 20 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b261))).map Grid.toRows)
private def box27970_15_gram8_run64 : Option (Grid 12) := box27970_15_gram8_run64Rows.map Grid.ofRows
private theorem box27970_15_gram8_run64_eq : (box27970_15_gram8_run32.bind (run row27970Orientation.signs 20 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b261)) = box27970_15_gram8_run64 := by decide +kernel

private theorem box27970_15_gram8_run : box27970_15_gram7_left.bind (run row27970Orientation.signs 84 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b26121b0a3b9a1b661b36083ba63ba53a05360b286b1b26121b0a3b963b961b3ba63b26121b096baa3b963b961b4ba63ba5364b1b26121b096baa3b961b3ba63ba53b261a3b963b961b4ba6396b164b150b1a031a3b961b461b381939183b083ba6364b180b163b980b996a5a39563b498b365b391b361b3ba93b08353b143b1b031) = box27970_15_gram8_run64 :=
  run_from_eq row27970Orientation.signs 32 52 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b26121b0a3b9a1b661b36083ba63ba53a05360b286b1b26121b0a3b963b961b3ba63b26121b096baa3b963b961b4ba63ba5364b1b26121b096baa3b961b3ba63ba53b261a3b963b961b4ba6396b164b150b1a031a3b961b461b381939183b083ba6364b180b163b980b996a5a39563b498b365b391b361b3ba93b08353b143b1b031 box27970_15_gram8_run0_eq (run_from_eq row27970Orientation.signs 32 20 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b26121b0a3b9a1b661b36083ba63ba53a05360b286b1b26121b0a3b963b961b3ba63b26121b096baa3b963b961b4ba63ba5364b1b26121b096baa3b961b3ba63ba53 box27970_15_gram8_run32_eq (box27970_15_gram8_run64_eq))

def box27970_15_gram8 : Tree 12 := .close 84 0xb231213032b992a6a2b192b132b192818271b2612130321096ba92a632a6a2b0ba53a062a2b1b26121b0a3b9a1b661b36083ba63ba53a05360b286b1b26121b0a3b963b961b3ba63b26121b096baa3b963b961b4ba63ba5364b1b26121b096baa3b961b3ba63ba53b261a3b963b961b4ba6396b164b150b1a031a3b961b461b381939183b083ba6364b180b163b980b996a5a39563b498b365b391b361b3ba93b08353b143b1b031
private theorem box27970_15_gram8_checked : box27970_15_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram8_run (by decide +kernel)

private def box27970_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram7_right.bind (run row27970Orientation.signs 16 0xb08380b163b996a565b361b38193b08380b1809163b996a598b365b391b3b083))).map Grid.toRows)
private def box27970_15_gram9_run0 : Option (Grid 12) := box27970_15_gram9_run0Rows.map Grid.ofRows
private theorem box27970_15_gram9_run0_eq : (box27970_15_gram7_right.bind (run row27970Orientation.signs 16 0xb08380b163b996a565b361b38193b08380b1809163b996a598b365b391b3b083)) = box27970_15_gram9_run0 := by decide +kernel

private theorem box27970_15_gram9_run : box27970_15_gram7_right.bind (run row27970Orientation.signs 16 0xb08380b163b996a565b361b38193b08380b1809163b996a598b365b391b3b083) = box27970_15_gram9_run0 :=
  box27970_15_gram9_run0_eq

private def box27970_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram9_run0 0 0 1 11 (36189504918177) false).map Grid.toRows)
private def box27970_15_gram9_left : Option (Grid 12) := box27970_15_gram9_leftRows.map Grid.ofRows
private theorem box27970_15_gram9_left_eq : splitChild? row27970Orientation.signs box27970_15_gram9_run0 0 0 1 11 (36189504918177) false = box27970_15_gram9_left := by decide +kernel

private def box27970_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram9_run0 0 0 1 11 (36189504918177) true).map Grid.toRows)
private def box27970_15_gram9_right : Option (Grid 12) := box27970_15_gram9_rightRows.map Grid.ofRows
private theorem box27970_15_gram9_right_eq : splitChild? row27970Orientation.signs box27970_15_gram9_run0 0 0 1 11 (36189504918177) true = box27970_15_gram9_right := by decide +kernel

private def box27970_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram9_left.bind (run row27970Orientation.signs 17 0x603161b06130631060b99083607276b180b170b1b78171b461b481b3b781b451b031))).map Grid.toRows)
private def box27970_15_gram10_run0 : Option (Grid 12) := box27970_15_gram10_run0Rows.map Grid.ofRows
private theorem box27970_15_gram10_run0_eq : (box27970_15_gram9_left.bind (run row27970Orientation.signs 17 0x603161b06130631060b99083607276b180b170b1b78171b461b481b3b781b451b031)) = box27970_15_gram10_run0 := by decide +kernel

private theorem box27970_15_gram10_run : box27970_15_gram9_left.bind (run row27970Orientation.signs 17 0x603161b06130631060b99083607276b180b170b1b78171b461b481b3b781b451b031) = box27970_15_gram10_run0 :=
  box27970_15_gram10_run0_eq

def box27970_15_gram10 : Tree 12 := .close 17 0x603161b06130631060b99083607276b180b170b1b78171b461b481b3b781b451b031
private theorem box27970_15_gram10_checked : box27970_15_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram10_run (by decide +kernel)

private def box27970_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram9_right.bind (run row27970Orientation.signs 18 0x1063607276b170b1b781631071b4607276b170b1b781603171b461b461b3b781b451b031))).map Grid.toRows)
private def box27970_15_gram11_run0 : Option (Grid 12) := box27970_15_gram11_run0Rows.map Grid.ofRows
private theorem box27970_15_gram11_run0_eq : (box27970_15_gram9_right.bind (run row27970Orientation.signs 18 0x1063607276b170b1b781631071b4607276b170b1b781603171b461b461b3b781b451b031)) = box27970_15_gram11_run0 := by decide +kernel

private theorem box27970_15_gram11_run : box27970_15_gram9_right.bind (run row27970Orientation.signs 18 0x1063607276b170b1b781631071b4607276b170b1b781603171b461b461b3b781b451b031) = box27970_15_gram11_run0 :=
  box27970_15_gram11_run0_eq

def box27970_15_gram11 : Tree 12 := .close 18 0x1063607276b170b1b781631071b4607276b170b1b781603171b461b461b3b781b451b031
private theorem box27970_15_gram11_checked : box27970_15_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram11_run (by decide +kernel)

def box27970_15_gram9 : Tree 12 := .split 16 0xb08380b163b996a565b361b38193b08380b1809163b996a598b365b391b3b083 1 11 (36189504918177) box27970_15_gram10 box27970_15_gram11
private theorem box27970_15_gram9_checked : box27970_15_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram9_run box27970_15_gram9_left_eq box27970_15_gram9_right_eq box27970_15_gram10_checked box27970_15_gram11_checked

def box27970_15_gram7 : Tree 12 := .split 32 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a553b1b451b031 3 11 (-153504330869491) box27970_15_gram8 box27970_15_gram9
private theorem box27970_15_gram7_checked : box27970_15_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram7_run box27970_15_gram7_left_eq box27970_15_gram7_right_eq box27970_15_gram8_checked box27970_15_gram9_checked

private def box27970_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram6_right.bind (run row27970Orientation.signs 28 0x63b996a561b465b364b180b140b163b973b896a575b465b361b3b083b78163b996a565b38193a093809163b996a5a39591b353b1b451b031))).map Grid.toRows)
private def box27970_15_gram12_run0 : Option (Grid 12) := box27970_15_gram12_run0Rows.map Grid.ofRows
private theorem box27970_15_gram12_run0_eq : (box27970_15_gram6_right.bind (run row27970Orientation.signs 28 0x63b996a561b465b364b180b140b163b973b896a575b465b361b3b083b78163b996a565b38193a093809163b996a5a39591b353b1b451b031)) = box27970_15_gram12_run0 := by decide +kernel

private theorem box27970_15_gram12_run : box27970_15_gram6_right.bind (run row27970Orientation.signs 28 0x63b996a561b465b364b180b140b163b973b896a575b465b361b3b083b78163b996a565b38193a093809163b996a5a39591b353b1b451b031) = box27970_15_gram12_run0 :=
  box27970_15_gram12_run0_eq

private def box27970_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram12_run0 0 0 3 11 (-153504330869491) false).map Grid.toRows)
private def box27970_15_gram12_left : Option (Grid 12) := box27970_15_gram12_leftRows.map Grid.ofRows
private theorem box27970_15_gram12_left_eq : splitChild? row27970Orientation.signs box27970_15_gram12_run0 0 0 3 11 (-153504330869491) false = box27970_15_gram12_left := by decide +kernel

private def box27970_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram12_run0 0 0 3 11 (-153504330869491) true).map Grid.toRows)
private def box27970_15_gram12_right : Option (Grid 12) := box27970_15_gram12_rightRows.map Grid.ofRows
private theorem box27970_15_gram12_right_eq : splitChild? row27970Orientation.signs box27970_15_gram12_run0 0 0 3 11 (-153504330869491) true = box27970_15_gram12_right := by decide +kernel

private def box27970_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram12_left.bind (run row27970Orientation.signs 29 0x90a49083a053a062a2b150b140b1ba91b26194b02130321060b9a1b621b698b396b391b361b390b380b3b083ba53965360b263b153b1b261b031))).map Grid.toRows)
private def box27970_15_gram13_run0 : Option (Grid 12) := box27970_15_gram13_run0Rows.map Grid.ofRows
private theorem box27970_15_gram13_run0_eq : (box27970_15_gram12_left.bind (run row27970Orientation.signs 29 0x90a49083a053a062a2b150b140b1ba91b26194b02130321060b9a1b621b698b396b391b361b390b380b3b083ba53965360b263b153b1b261b031)) = box27970_15_gram13_run0 := by decide +kernel

private theorem box27970_15_gram13_run : box27970_15_gram12_left.bind (run row27970Orientation.signs 29 0x90a49083a053a062a2b150b140b1ba91b26194b02130321060b9a1b621b698b396b391b361b390b380b3b083ba53965360b263b153b1b261b031) = box27970_15_gram13_run0 :=
  box27970_15_gram13_run0_eq

def box27970_15_gram13 : Tree 12 := .close 29 0x90a49083a053a062a2b150b140b1ba91b26194b02130321060b9a1b621b698b396b391b361b390b380b3b083ba53965360b263b153b1b261b031
private theorem box27970_15_gram13_checked : box27970_15_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram13_run (by decide +kernel)

private def box27970_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram12_right.bind (run row27970Orientation.signs 32 0x321021ba32b992a6a1b4a2b192b192818271b26196a0ba90213032a6a062a2b0ba90a253a053a062b26132502130a3b95273ba63a25360b2b2613250a3b992a6a1865273ba633250a3b960b973b852b675b461b496b365b361b3ba93a8935273ba6364b1b7813250a3b963b952b665b361b381939683918390835273ba6350b163b996a563b498b365b391b380b3b08343b1))).map Grid.toRows)
private def box27970_15_gram14_run0 : Option (Grid 12) := box27970_15_gram14_run0Rows.map Grid.ofRows
private theorem box27970_15_gram14_run0_eq : (box27970_15_gram12_right.bind (run row27970Orientation.signs 32 0x321021ba32b992a6a1b4a2b192b192818271b26196a0ba90213032a6a062a2b0ba90a253a053a062b26132502130a3b95273ba63a25360b2b2613250a3b992a6a1865273ba633250a3b960b973b852b675b461b496b365b361b3ba93a8935273ba6364b1b7813250a3b963b952b665b361b381939683918390835273ba6350b163b996a563b498b365b391b380b3b08343b1)) = box27970_15_gram14_run0 := by decide +kernel

private def box27970_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram14_run0.bind (run row27970Orientation.signs 32 0x321021ba32b992a6a1b4a2b192b192818271b26196a0ba90213032a6a062a2b0ba90a253a053a062b26132502130a3b95273ba63a25360b2b2613250a3b992a6a1865273ba633250a3b960b973b852b675b4))).map Grid.toRows)
private def box27970_15_gram14_run32 : Option (Grid 12) := box27970_15_gram14_run32Rows.map Grid.ofRows
private theorem box27970_15_gram14_run32_eq : (box27970_15_gram14_run0.bind (run row27970Orientation.signs 32 0x321021ba32b992a6a1b4a2b192b192818271b26196a0ba90213032a6a062a2b0ba90a253a053a062b26132502130a3b95273ba63a25360b2b2613250a3b992a6a1865273ba633250a3b960b973b852b675b4)) = box27970_15_gram14_run32 := by decide +kernel

private def box27970_15_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram14_run32.bind (run row27970Orientation.signs 9 0x321021ba32b992a6a1b4a2b192b192818271))).map Grid.toRows)
private def box27970_15_gram14_run64 : Option (Grid 12) := box27970_15_gram14_run64Rows.map Grid.ofRows
private theorem box27970_15_gram14_run64_eq : (box27970_15_gram14_run32.bind (run row27970Orientation.signs 9 0x321021ba32b992a6a1b4a2b192b192818271)) = box27970_15_gram14_run64 := by decide +kernel

private theorem box27970_15_gram14_run : box27970_15_gram12_right.bind (run row27970Orientation.signs 73 0x321021ba32b992a6a1b4a2b192b192818271b26196a0ba90213032a6a062a2b0ba90a253a053a062b26132502130a3b95273ba63a25360b2b2613250a3b992a6a1865273ba633250a3b960b973b852b675b461b496b365b361b3ba93a8935273ba6364b1b7813250a3b963b952b665b361b381939683918390835273ba6350b163b996a563b498b365b391b380b3b08343b1) = box27970_15_gram14_run64 :=
  run_from_eq row27970Orientation.signs 32 41 0x321021ba32b992a6a1b4a2b192b192818271b26196a0ba90213032a6a062a2b0ba90a253a053a062b26132502130a3b95273ba63a25360b2b2613250a3b992a6a1865273ba633250a3b960b973b852b675b461b496b365b361b3ba93a8935273ba6364b1b7813250a3b963b952b665b361b381939683918390835273ba6350b163b996a563b498b365b391b380b3b08343b1 box27970_15_gram14_run0_eq (run_from_eq row27970Orientation.signs 32 9 0x321021ba32b992a6a1b4a2b192b192818271b26196a0ba90213032a6a062a2b0ba90a253a053a062b26132502130a3b95273ba63a25360b2b2613250a3b992a6a1865273ba633250a3b960b973b852b675b4 box27970_15_gram14_run32_eq (box27970_15_gram14_run64_eq))

def box27970_15_gram14 : Tree 12 := .close 73 0x321021ba32b992a6a1b4a2b192b192818271b26196a0ba90213032a6a062a2b0ba90a253a053a062b26132502130a3b95273ba63a25360b2b2613250a3b992a6a1865273ba633250a3b960b973b852b675b461b496b365b361b3ba93a8935273ba6364b1b7813250a3b963b952b665b361b381939683918390835273ba6350b163b996a563b498b365b391b380b3b08343b1
private theorem box27970_15_gram14_checked : box27970_15_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram14_run (by decide +kernel)

def box27970_15_gram12 : Tree 12 := .split 28 0x63b996a561b465b364b180b140b163b973b896a575b465b361b3b083b78163b996a565b38193a093809163b996a5a39591b353b1b451b031 3 11 (-153504330869491) box27970_15_gram13 box27970_15_gram14
private theorem box27970_15_gram12_checked : box27970_15_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram12_run box27970_15_gram12_left_eq box27970_15_gram12_right_eq box27970_15_gram13_checked box27970_15_gram14_checked

def box27970_15_gram6 : Tree 12 := .split 2 0x809398b3 1 11 (42502637882753) box27970_15_gram7 box27970_15_gram12
private theorem box27970_15_gram6_checked : box27970_15_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram6_run box27970_15_gram6_left_eq box27970_15_gram6_right_eq box27970_15_gram7_checked box27970_15_gram12_checked

private def box27970_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram5_right.bind (run row27970Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27970_15_gram15_run0 : Option (Grid 12) := box27970_15_gram15_run0Rows.map Grid.ofRows
private theorem box27970_15_gram15_run0_eq : (box27970_15_gram5_right.bind (run row27970Orientation.signs 3 0xb083809398b3)) = box27970_15_gram15_run0 := by decide +kernel

private theorem box27970_15_gram15_run : box27970_15_gram5_right.bind (run row27970Orientation.signs 3 0xb083809398b3) = box27970_15_gram15_run0 :=
  box27970_15_gram15_run0_eq

private def box27970_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram15_run0 0 0 1 11 (42502637882753) false).map Grid.toRows)
private def box27970_15_gram15_left : Option (Grid 12) := box27970_15_gram15_leftRows.map Grid.ofRows
private theorem box27970_15_gram15_left_eq : splitChild? row27970Orientation.signs box27970_15_gram15_run0 0 0 1 11 (42502637882753) false = box27970_15_gram15_left := by decide +kernel

private def box27970_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram15_run0 0 0 1 11 (42502637882753) true).map Grid.toRows)
private def box27970_15_gram15_right : Option (Grid 12) := box27970_15_gram15_rightRows.map Grid.ofRows
private theorem box27970_15_gram15_right_eq : splitChild? row27970Orientation.signs box27970_15_gram15_run0 0 0 1 11 (42502637882753) true = box27970_15_gram15_right := by decide +kernel

private def box27970_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram15_left.bind (run row27970Orientation.signs 9 0x61b464b161b363b991b896b481b3b271b451))).map Grid.toRows)
private def box27970_15_gram16_run0 : Option (Grid 12) := box27970_15_gram16_run0Rows.map Grid.ofRows
private theorem box27970_15_gram16_run0_eq : (box27970_15_gram15_left.bind (run row27970Orientation.signs 9 0x61b464b161b363b991b896b481b3b271b451)) = box27970_15_gram16_run0 := by decide +kernel

private theorem box27970_15_gram16_run : box27970_15_gram15_left.bind (run row27970Orientation.signs 9 0x61b464b161b363b991b896b481b3b271b451) = box27970_15_gram16_run0 :=
  box27970_15_gram16_run0_eq

private def box27970_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram16_run0 0 0 3 11 (-131026520157511) false).map Grid.toRows)
private def box27970_15_gram16_left : Option (Grid 12) := box27970_15_gram16_leftRows.map Grid.ofRows
private theorem box27970_15_gram16_left_eq : splitChild? row27970Orientation.signs box27970_15_gram16_run0 0 0 3 11 (-131026520157511) false = box27970_15_gram16_left := by decide +kernel

private def box27970_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram16_run0 0 0 3 11 (-131026520157511) true).map Grid.toRows)
private def box27970_15_gram16_right : Option (Grid 12) := box27970_15_gram16_rightRows.map Grid.ofRows
private theorem box27970_15_gram16_right_eq : splitChild? row27970Orientation.signs box27970_15_gram16_run0 0 0 3 11 (-131026520157511) true = box27970_15_gram16_right := by decide +kernel

private def box27970_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram16_left.bind (run row27970Orientation.signs 32 0xb1606130631063b960b961b3607276b170b1b781968161b063b960b971b4607276b170b1b78171b461b461b3908364b180b1b7819681b03163b971b461b38193b091b781968163b996a598b365b391b381b361b3))).map Grid.toRows)
private def box27970_15_gram17_run0 : Option (Grid 12) := box27970_15_gram17_run0Rows.map Grid.ofRows
private theorem box27970_15_gram17_run0_eq : (box27970_15_gram16_left.bind (run row27970Orientation.signs 32 0xb1606130631063b960b961b3607276b170b1b781968161b063b960b971b4607276b170b1b78171b461b461b3908364b180b1b7819681b03163b971b461b38193b091b781968163b996a598b365b391b381b361b3)) = box27970_15_gram17_run0 := by decide +kernel

private def box27970_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram17_run0.bind (run row27970Orientation.signs 10 0xb1606130631063b960b961b3607276b170b1b781))).map Grid.toRows)
private def box27970_15_gram17_run32 : Option (Grid 12) := box27970_15_gram17_run32Rows.map Grid.ofRows
private theorem box27970_15_gram17_run32_eq : (box27970_15_gram17_run0.bind (run row27970Orientation.signs 10 0xb1606130631063b960b961b3607276b170b1b781)) = box27970_15_gram17_run32 := by decide +kernel

private theorem box27970_15_gram17_run : box27970_15_gram16_left.bind (run row27970Orientation.signs 42 0xb1606130631063b960b961b3607276b170b1b781968161b063b960b971b4607276b170b1b78171b461b461b3908364b180b1b7819681b03163b971b461b38193b091b781968163b996a598b365b391b381b361b3) = box27970_15_gram17_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0xb1606130631063b960b961b3607276b170b1b781968161b063b960b971b4607276b170b1b78171b461b461b3908364b180b1b7819681b03163b971b461b38193b091b781968163b996a598b365b391b381b361b3 box27970_15_gram17_run0_eq (box27970_15_gram17_run32_eq)

def box27970_15_gram17 : Tree 12 := .close 42 0xb1606130631063b960b961b3607276b170b1b781968161b063b960b971b4607276b170b1b78171b461b461b3908364b180b1b7819681b03163b971b461b38193b091b781968163b996a598b365b391b381b361b3
private theorem box27970_15_gram17_checked : box27970_15_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram17_run (by decide +kernel)

private def box27970_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram16_right.bind (run row27970Orientation.signs 32 0x60836372607286b176b170b1b78161b0321063b973b871b461b3607276b180b170b160b1b781968121b063b971b461b38193b7819681b27121b063b998b391b381b3b031))).map Grid.toRows)
private def box27970_15_gram18_run0 : Option (Grid 12) := box27970_15_gram18_run0Rows.map Grid.ofRows
private theorem box27970_15_gram18_run0_eq : (box27970_15_gram16_right.bind (run row27970Orientation.signs 32 0x60836372607286b176b170b1b78161b0321063b973b871b461b3607276b180b170b160b1b781968121b063b971b461b38193b7819681b27121b063b998b391b381b3b031)) = box27970_15_gram18_run0 := by decide +kernel

private def box27970_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram18_run0.bind (run row27970Orientation.signs 2 0x60836372))).map Grid.toRows)
private def box27970_15_gram18_run32 : Option (Grid 12) := box27970_15_gram18_run32Rows.map Grid.ofRows
private theorem box27970_15_gram18_run32_eq : (box27970_15_gram18_run0.bind (run row27970Orientation.signs 2 0x60836372)) = box27970_15_gram18_run32 := by decide +kernel

private theorem box27970_15_gram18_run : box27970_15_gram16_right.bind (run row27970Orientation.signs 34 0x60836372607286b176b170b1b78161b0321063b973b871b461b3607276b180b170b160b1b781968121b063b971b461b38193b7819681b27121b063b998b391b381b3b031) = box27970_15_gram18_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x60836372607286b176b170b1b78161b0321063b973b871b461b3607276b180b170b160b1b781968121b063b971b461b38193b7819681b27121b063b998b391b381b3b031 box27970_15_gram18_run0_eq (box27970_15_gram18_run32_eq)

def box27970_15_gram18 : Tree 12 := .close 34 0x60836372607286b176b170b1b78161b0321063b973b871b461b3607276b180b170b160b1b781968121b063b971b461b38193b7819681b27121b063b998b391b381b3b031
private theorem box27970_15_gram18_checked : box27970_15_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram18_run (by decide +kernel)

def box27970_15_gram16 : Tree 12 := .split 9 0x61b464b161b363b991b896b481b3b271b451 3 11 (-131026520157511) box27970_15_gram17 box27970_15_gram18
private theorem box27970_15_gram16_checked : box27970_15_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram16_run box27970_15_gram16_left_eq box27970_15_gram16_right_eq box27970_15_gram17_checked box27970_15_gram18_checked

private def box27970_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram15_right.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
private def box27970_15_gram19_run0 : Option (Grid 12) := box27970_15_gram19_run0Rows.map Grid.ofRows
private theorem box27970_15_gram19_run0_eq : (box27970_15_gram15_right.bind (run row27970Orientation.signs 1 0xb451)) = box27970_15_gram19_run0 := by decide +kernel

private theorem box27970_15_gram19_run : box27970_15_gram15_right.bind (run row27970Orientation.signs 1 0xb451) = box27970_15_gram19_run0 :=
  box27970_15_gram19_run0_eq

private def box27970_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram19_run0 0 0 3 11 (-131026520157511) false).map Grid.toRows)
private def box27970_15_gram19_left : Option (Grid 12) := box27970_15_gram19_leftRows.map Grid.ofRows
private theorem box27970_15_gram19_left_eq : splitChild? row27970Orientation.signs box27970_15_gram19_run0 0 0 3 11 (-131026520157511) false = box27970_15_gram19_left := by decide +kernel

private def box27970_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram19_run0 0 0 3 11 (-131026520157511) true).map Grid.toRows)
private def box27970_15_gram19_right : Option (Grid 12) := box27970_15_gram19_rightRows.map Grid.ofRows
private theorem box27970_15_gram19_right_eq : splitChild? row27970Orientation.signs box27970_15_gram19_run0 0 0 3 11 (-131026520157511) true = box27970_15_gram19_right := by decide +kernel

private def box27970_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram19_left.bind (run row27970Orientation.signs 12 0x61b3b08363b981939683809163b996a563b498b391b343b1))).map Grid.toRows)
private def box27970_15_gram20_run0 : Option (Grid 12) := box27970_15_gram20_run0Rows.map Grid.ofRows
private theorem box27970_15_gram20_run0_eq : (box27970_15_gram19_left.bind (run row27970Orientation.signs 12 0x61b3b08363b981939683809163b996a563b498b391b343b1)) = box27970_15_gram20_run0 := by decide +kernel

private theorem box27970_15_gram20_run : box27970_15_gram19_left.bind (run row27970Orientation.signs 12 0x61b3b08363b981939683809163b996a563b498b391b343b1) = box27970_15_gram20_run0 :=
  box27970_15_gram20_run0_eq

private def box27970_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram20_run0 0 0 1 11 (48815770847328) false).map Grid.toRows)
private def box27970_15_gram20_left : Option (Grid 12) := box27970_15_gram20_leftRows.map Grid.ofRows
private theorem box27970_15_gram20_left_eq : splitChild? row27970Orientation.signs box27970_15_gram20_run0 0 0 1 11 (48815770847328) false = box27970_15_gram20_left := by decide +kernel

private def box27970_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram20_run0 0 0 1 11 (48815770847328) true).map Grid.toRows)
private def box27970_15_gram20_right : Option (Grid 12) := box27970_15_gram20_rightRows.map Grid.ofRows
private theorem box27970_15_gram20_right_eq : splitChild? row27970Orientation.signs box27970_15_gram20_run0 0 0 1 11 (48815770847328) true = box27970_15_gram20_right := by decide +kernel

private def box27970_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram20_left.bind (run row27970Orientation.signs 22 0x706276b170b1b78161b060b971b496839083607276b180b170b1b78163b471b461b481b364b1b781b451b031))).map Grid.toRows)
private def box27970_15_gram21_run0 : Option (Grid 12) := box27970_15_gram21_run0Rows.map Grid.ofRows
private theorem box27970_15_gram21_run0_eq : (box27970_15_gram20_left.bind (run row27970Orientation.signs 22 0x706276b170b1b78161b060b971b496839083607276b180b170b1b78163b471b461b481b364b1b781b451b031)) = box27970_15_gram21_run0 := by decide +kernel

private theorem box27970_15_gram21_run : box27970_15_gram20_left.bind (run row27970Orientation.signs 22 0x706276b170b1b78161b060b971b496839083607276b180b170b1b78163b471b461b481b364b1b781b451b031) = box27970_15_gram21_run0 :=
  box27970_15_gram21_run0_eq

def box27970_15_gram21 : Tree 12 := .close 22 0x706276b170b1b78161b060b971b496839083607276b180b170b1b78163b471b461b481b364b1b781b451b031
private theorem box27970_15_gram21_checked : box27970_15_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram21_run (by decide +kernel)

private def box27970_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram20_right.bind (run row27970Orientation.signs 32 0x913090a4a062a2b0ba90a05360b2a062a2b1b26194b091b021b0a3b960b961b4a194ba939083ba6360b264b1b261534194b091b021b04310a3b980b496b361b3ba6384b150b140b1b261b03163b981939683b083908363b461b491b361b380b3b08364b143b180b1b451b031))).map Grid.toRows)
private def box27970_15_gram22_run0 : Option (Grid 12) := box27970_15_gram22_run0Rows.map Grid.ofRows
private theorem box27970_15_gram22_run0_eq : (box27970_15_gram20_right.bind (run row27970Orientation.signs 32 0x913090a4a062a2b0ba90a05360b2a062a2b1b26194b091b021b0a3b960b961b4a194ba939083ba6360b264b1b261534194b091b021b04310a3b980b496b361b3ba6384b150b140b1b261b03163b981939683b083908363b461b491b361b380b3b08364b143b180b1b451b031)) = box27970_15_gram22_run0 := by decide +kernel

private def box27970_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram22_run0.bind (run row27970Orientation.signs 22 0x913090a4a062a2b0ba90a05360b2a062a2b1b26194b091b021b0a3b960b961b4a194ba939083ba6360b264b1))).map Grid.toRows)
private def box27970_15_gram22_run32 : Option (Grid 12) := box27970_15_gram22_run32Rows.map Grid.ofRows
private theorem box27970_15_gram22_run32_eq : (box27970_15_gram22_run0.bind (run row27970Orientation.signs 22 0x913090a4a062a2b0ba90a05360b2a062a2b1b26194b091b021b0a3b960b961b4a194ba939083ba6360b264b1)) = box27970_15_gram22_run32 := by decide +kernel

private theorem box27970_15_gram22_run : box27970_15_gram20_right.bind (run row27970Orientation.signs 54 0x913090a4a062a2b0ba90a05360b2a062a2b1b26194b091b021b0a3b960b961b4a194ba939083ba6360b264b1b261534194b091b021b04310a3b980b496b361b3ba6384b150b140b1b261b03163b981939683b083908363b461b491b361b380b3b08364b143b180b1b451b031) = box27970_15_gram22_run32 :=
  run_from_eq row27970Orientation.signs 32 22 0x913090a4a062a2b0ba90a05360b2a062a2b1b26194b091b021b0a3b960b961b4a194ba939083ba6360b264b1b261534194b091b021b04310a3b980b496b361b3ba6384b150b140b1b261b03163b981939683b083908363b461b491b361b380b3b08364b143b180b1b451b031 box27970_15_gram22_run0_eq (box27970_15_gram22_run32_eq)

def box27970_15_gram22 : Tree 12 := .close 54 0x913090a4a062a2b0ba90a05360b2a062a2b1b26194b091b021b0a3b960b961b4a194ba939083ba6360b264b1b261534194b091b021b04310a3b980b496b361b3ba6384b150b140b1b261b03163b981939683b083908363b461b491b361b380b3b08364b143b180b1b451b031
private theorem box27970_15_gram22_checked : box27970_15_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram22_run (by decide +kernel)

def box27970_15_gram20 : Tree 12 := .split 12 0x61b3b08363b981939683809163b996a563b498b391b343b1 1 11 (48815770847328) box27970_15_gram21 box27970_15_gram22
private theorem box27970_15_gram20_checked : box27970_15_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram20_run box27970_15_gram20_left_eq box27970_15_gram20_right_eq box27970_15_gram21_checked box27970_15_gram22_checked

private def box27970_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram19_right.bind (run row27970Orientation.signs 32 0x613063b960b9607276b170b1b781968161b060b971b49083607276b180b170b1b78171b461b461b38193b781b03163b971b491b39683b0838091b78163b991b863b498b391b381b343b1))).map Grid.toRows)
private def box27970_15_gram23_run0 : Option (Grid 12) := box27970_15_gram23_run0Rows.map Grid.ofRows
private theorem box27970_15_gram23_run0_eq : (box27970_15_gram19_right.bind (run row27970Orientation.signs 32 0x613063b960b9607276b170b1b781968161b060b971b49083607276b180b170b1b78171b461b461b38193b781b03163b971b491b39683b0838091b78163b991b863b498b391b381b343b1)) = box27970_15_gram23_run0 := by decide +kernel

private def box27970_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram23_run0.bind (run row27970Orientation.signs 5 0x613063b960b9607276b1))).map Grid.toRows)
private def box27970_15_gram23_run32 : Option (Grid 12) := box27970_15_gram23_run32Rows.map Grid.ofRows
private theorem box27970_15_gram23_run32_eq : (box27970_15_gram23_run0.bind (run row27970Orientation.signs 5 0x613063b960b9607276b1)) = box27970_15_gram23_run32 := by decide +kernel

private theorem box27970_15_gram23_run : box27970_15_gram19_right.bind (run row27970Orientation.signs 37 0x613063b960b9607276b170b1b781968161b060b971b49083607276b180b170b1b78171b461b461b38193b781b03163b971b491b39683b0838091b78163b991b863b498b391b381b343b1) = box27970_15_gram23_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0x613063b960b9607276b170b1b781968161b060b971b49083607276b180b170b1b78171b461b461b38193b781b03163b971b491b39683b0838091b78163b991b863b498b391b381b343b1 box27970_15_gram23_run0_eq (box27970_15_gram23_run32_eq)

def box27970_15_gram23 : Tree 12 := .close 37 0x613063b960b9607276b170b1b781968161b060b971b49083607276b180b170b1b78171b461b461b38193b781b03163b971b491b39683b0838091b78163b991b863b498b391b381b343b1
private theorem box27970_15_gram23_checked : box27970_15_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram23_run (by decide +kernel)

def box27970_15_gram19 : Tree 12 := .split 1 0xb451 3 11 (-131026520157511) box27970_15_gram20 box27970_15_gram23
private theorem box27970_15_gram19_checked : box27970_15_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram19_run box27970_15_gram19_left_eq box27970_15_gram19_right_eq box27970_15_gram20_checked box27970_15_gram23_checked

def box27970_15_gram15 : Tree 12 := .split 3 0xb083809398b3 1 11 (42502637882753) box27970_15_gram16 box27970_15_gram19
private theorem box27970_15_gram15_checked : box27970_15_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram15_run box27970_15_gram15_left_eq box27970_15_gram15_right_eq box27970_15_gram16_checked box27970_15_gram19_checked

def box27970_15_gram5 : Tree 12 := .split 1 0xb781 3 11 (-142265425513501) box27970_15_gram6 box27970_15_gram15
theorem box27970_15_gram5_checked : box27970_15_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram5_run box27970_15_gram5_left_eq box27970_15_gram5_right_eq box27970_15_gram6_checked box27970_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
