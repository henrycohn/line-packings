module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram1526_run : box27686_26_gram1525_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1525_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1525_left

private def box27686_26_gram1526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1525_left 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1526_left : Option (Grid 12) := box27686_26_gram1526_leftRows.map Grid.ofRows
private theorem box27686_26_gram1526_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1525_left 0 0 1 7 (-38946335238856) false = box27686_26_gram1526_left := by decide +kernel

private def box27686_26_gram1526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1525_left 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1526_right : Option (Grid 12) := box27686_26_gram1526_rightRows.map Grid.ofRows
private theorem box27686_26_gram1526_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1525_left 0 0 1 7 (-38946335238856) true = box27686_26_gram1526_right := by decide +kernel

private def box27686_26_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1526_left.bind (run row27686Orientation.signs 12 0x547176514031984084a743a7807387a175a1a471a3716371))).map Grid.toRows)
private def box27686_26_gram1527_run0 : Option (Grid 12) := box27686_26_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1527_run0_eq : (box27686_26_gram1526_left.bind (run row27686Orientation.signs 12 0x547176514031984084a743a7807387a175a1a471a3716371)) = box27686_26_gram1527_run0 := by decide +kernel

private theorem box27686_26_gram1527_run : box27686_26_gram1526_left.bind (run row27686Orientation.signs 12 0x547176514031984084a743a7807387a175a1a471a3716371) = box27686_26_gram1527_run0 :=
  box27686_26_gram1527_run0_eq

private def box27686_26_gram1527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1527_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram1527_left : Option (Grid 12) := box27686_26_gram1527_leftRows.map Grid.ofRows
private theorem box27686_26_gram1527_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1527_run0 0 0 3 7 (84961771122275) false = box27686_26_gram1527_left := by decide +kernel

private def box27686_26_gram1527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1527_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram1527_right : Option (Grid 12) := box27686_26_gram1527_rightRows.map Grid.ofRows
private theorem box27686_26_gram1527_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1527_run0 0 0 3 7 (84961771122275) true = box27686_26_gram1527_right := by decide +kernel

private def box27686_26_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1527_left.bind (run row27686Orientation.signs 18 0x6352849381935273217391436372534140313270984043a784938073a371537143717031))).map Grid.toRows)
private def box27686_26_gram1528_run0 : Option (Grid 12) := box27686_26_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1528_run0_eq : (box27686_26_gram1527_left.bind (run row27686Orientation.signs 18 0x6352849381935273217391436372534140313270984043a784938073a371537143717031)) = box27686_26_gram1528_run0 := by decide +kernel

private theorem box27686_26_gram1528_run : box27686_26_gram1527_left.bind (run row27686Orientation.signs 18 0x6352849381935273217391436372534140313270984043a784938073a371537143717031) = box27686_26_gram1528_run0 :=
  box27686_26_gram1528_run0_eq

private def box27686_26_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1528_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1528_left : Option (Grid 12) := box27686_26_gram1528_leftRows.map Grid.ofRows
private theorem box27686_26_gram1528_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1528_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1528_left := by decide +kernel

private def box27686_26_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1528_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1528_right : Option (Grid 12) := box27686_26_gram1528_rightRows.map Grid.ofRows
private theorem box27686_26_gram1528_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1528_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1528_right := by decide +kernel

private def box27686_26_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1528_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783635287a19671867195717621984096b861758193867352739173975363528471537195417621984061a59174978352738073a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1529_run0 : Option (Grid 12) := box27686_26_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1529_run0_eq : (box27686_26_gram1528_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783635287a19671867195717621984096b861758193867352739173975363528471537195417621984061a59174978352738073a653765387a175a184a154a1a471a371)) = box27686_26_gram1529_run0 := by decide +kernel

private def box27686_26_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1529_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967597836352))).map Grid.toRows)
private def box27686_26_gram1529_run32 : Option (Grid 12) := box27686_26_gram1529_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1529_run32_eq : (box27686_26_gram1529_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967597836352)) = box27686_26_gram1529_run32 := by decide +kernel

private theorem box27686_26_gram1529_run : box27686_26_gram1528_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b696759783635287a19671867195717621984096b861758193867352739173975363528471537195417621984061a59174978352738073a653765387a175a184a154a1a471a371) = box27686_26_gram1529_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b696759783635287a19671867195717621984096b861758193867352739173975363528471537195417621984061a59174978352738073a653765387a175a184a154a1a471a371 box27686_26_gram1529_run0_eq (box27686_26_gram1529_run32_eq)

def box27686_26_gram1529 : Tree 12 := .close 39 0x63b996b8b39898b696759783635287a19671867195717621984096b861758193867352739173975363528471537195417621984061a59174978352738073a653765387a175a184a154a1a471a371
private theorem box27686_26_gram1529_checked : box27686_26_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1528_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1529_run (by decide +kernel)

private def box27686_26_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1528_right.bind (run row27686Orientation.signs 32 0x409898b6967596718671762196b88675617598a39783854186217621a940984061a58573a653765363525371954182735273a073807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1530_run0 : Option (Grid 12) := box27686_26_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1530_run0_eq : (box27686_26_gram1528_right.bind (run row27686Orientation.signs 32 0x409898b6967596718671762196b88675617598a39783854186217621a940984061a58573a653765363525371954182735273a073807387a175a184a154a1a471a371)) = box27686_26_gram1530_run0 := by decide +kernel

private def box27686_26_gram1530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1530_run0.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_26_gram1530_run32 : Option (Grid 12) := box27686_26_gram1530_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1530_run32_eq : (box27686_26_gram1530_run0.bind (run row27686Orientation.signs 1 0x4098)) = box27686_26_gram1530_run32 := by decide +kernel

private theorem box27686_26_gram1530_run : box27686_26_gram1528_right.bind (run row27686Orientation.signs 33 0x409898b6967596718671762196b88675617598a39783854186217621a940984061a58573a653765363525371954182735273a073807387a175a184a154a1a471a371) = box27686_26_gram1530_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x409898b6967596718671762196b88675617598a39783854186217621a940984061a58573a653765363525371954182735273a073807387a175a184a154a1a471a371 box27686_26_gram1530_run0_eq (box27686_26_gram1530_run32_eq)

def box27686_26_gram1530 : Tree 12 := .close 33 0x409898b6967596718671762196b88675617598a39783854186217621a940984061a58573a653765363525371954182735273a073807387a175a184a154a1a471a371
private theorem box27686_26_gram1530_checked : box27686_26_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1528_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1530_run (by decide +kernel)

def box27686_26_gram1528 : Tree 12 := .split 18 0x6352849381935273217391436372534140313270984043a784938073a371537143717031 1 10 (101251313512862) box27686_26_gram1529 box27686_26_gram1530
private theorem box27686_26_gram1528_checked : box27686_26_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1527_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1528_run box27686_26_gram1528_left_eq box27686_26_gram1528_right_eq box27686_26_gram1529_checked box27686_26_gram1530_checked

private def box27686_26_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1527_right.bind (run row27686Orientation.signs 14 0x63729840849381932173914340313270984043a78073537143717031))).map Grid.toRows)
private def box27686_26_gram1531_run0 : Option (Grid 12) := box27686_26_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1531_run0_eq : (box27686_26_gram1527_right.bind (run row27686Orientation.signs 14 0x63729840849381932173914340313270984043a78073537143717031)) = box27686_26_gram1531_run0 := by decide +kernel

private theorem box27686_26_gram1531_run : box27686_26_gram1527_right.bind (run row27686Orientation.signs 14 0x63729840849381932173914340313270984043a78073537143717031) = box27686_26_gram1531_run0 :=
  box27686_26_gram1531_run0_eq

private def box27686_26_gram1531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1531_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1531_left : Option (Grid 12) := box27686_26_gram1531_leftRows.map Grid.ofRows
private theorem box27686_26_gram1531_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1531_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1531_left := by decide +kernel

private def box27686_26_gram1531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1531_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1531_right : Option (Grid 12) := box27686_26_gram1531_rightRows.map Grid.ofRows
private theorem box27686_26_gram1531_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1531_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1531_right := by decide +kernel

private def box27686_26_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1531_left.bind (run row27686Orientation.signs 32 0x409898b696759671867195719541762184a0984096b8867561759174978386738573807387a185a17621984061a5819385739753a65376539143635253719541403184a043a7917497835273a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1532_run0 : Option (Grid 12) := box27686_26_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1532_run0_eq : (box27686_26_gram1531_left.bind (run row27686Orientation.signs 32 0x409898b696759671867195719541762184a0984096b8867561759174978386738573807387a185a17621984061a5819385739753a65376539143635253719541403184a043a7917497835273a073807387a175a154a1a471a371)) = box27686_26_gram1532_run0 := by decide +kernel

private def box27686_26_gram1532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1532_run0.bind (run row27686Orientation.signs 13 0x409898b696759671867195719541762184a0984096b886756175))).map Grid.toRows)
private def box27686_26_gram1532_run32 : Option (Grid 12) := box27686_26_gram1532_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1532_run32_eq : (box27686_26_gram1532_run0.bind (run row27686Orientation.signs 13 0x409898b696759671867195719541762184a0984096b886756175)) = box27686_26_gram1532_run32 := by decide +kernel

private theorem box27686_26_gram1532_run : box27686_26_gram1531_left.bind (run row27686Orientation.signs 45 0x409898b696759671867195719541762184a0984096b8867561759174978386738573807387a185a17621984061a5819385739753a65376539143635253719541403184a043a7917497835273a073807387a175a154a1a471a371) = box27686_26_gram1532_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b696759671867195719541762184a0984096b8867561759174978386738573807387a185a17621984061a5819385739753a65376539143635253719541403184a043a7917497835273a073807387a175a154a1a471a371 box27686_26_gram1532_run0_eq (box27686_26_gram1532_run32_eq)

def box27686_26_gram1532 : Tree 12 := .close 45 0x409898b696759671867195719541762184a0984096b8867561759174978386738573807387a185a17621984061a5819385739753a65376539143635253719541403184a043a7917497835273a073807387a175a154a1a471a371
private theorem box27686_26_gram1532_checked : box27686_26_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1531_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1532_run (by decide +kernel)

private def box27686_26_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1531_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586719571762196b88675617598a3978386737621a94061a598a38193a6537653914363525371954185414031a94043a787a3a98385735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1533_run0 : Option (Grid 12) := box27686_26_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1533_run0_eq : (box27686_26_gram1531_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586719571762196b88675617598a3978386737621a94061a598a38193a6537653914363525371954185414031a94043a787a3a98385735273a07375a154a1a471a371)) = box27686_26_gram1533_run0 := by decide +kernel

private def box27686_26_gram1533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1533_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671))).map Grid.toRows)
private def box27686_26_gram1533_run32 : Option (Grid 12) := box27686_26_gram1533_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1533_run32_eq : (box27686_26_gram1533_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671)) = box27686_26_gram1533_run32 := by decide +kernel

private theorem box27686_26_gram1533_run : box27686_26_gram1531_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b69675637586719571762196b88675617598a3978386737621a94061a598a38193a6537653914363525371954185414031a94043a787a3a98385735273a07375a154a1a471a371) = box27686_26_gram1533_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b69675637586719571762196b88675617598a3978386737621a94061a598a38193a6537653914363525371954185414031a94043a787a3a98385735273a07375a154a1a471a371 box27686_26_gram1533_run0_eq (box27686_26_gram1533_run32_eq)

def box27686_26_gram1533 : Tree 12 := .close 39 0x63b996b8b39898b69675637586719571762196b88675617598a3978386737621a94061a598a38193a6537653914363525371954185414031a94043a787a3a98385735273a07375a154a1a471a371
private theorem box27686_26_gram1533_checked : box27686_26_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1531_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1533_run (by decide +kernel)

def box27686_26_gram1531 : Tree 12 := .split 14 0x63729840849381932173914340313270984043a78073537143717031 1 10 (101251313512862) box27686_26_gram1532 box27686_26_gram1533
private theorem box27686_26_gram1531_checked : box27686_26_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1527_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1531_run box27686_26_gram1531_left_eq box27686_26_gram1531_right_eq box27686_26_gram1532_checked box27686_26_gram1533_checked

def box27686_26_gram1527 : Tree 12 := .split 12 0x547176514031984084a743a7807387a175a1a471a3716371 3 7 (84961771122275) box27686_26_gram1528 box27686_26_gram1531
private theorem box27686_26_gram1527_checked : box27686_26_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1526_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1527_run box27686_26_gram1527_left_eq box27686_26_gram1527_right_eq box27686_26_gram1528_checked box27686_26_gram1531_checked

private def box27686_26_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1526_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031))).map Grid.toRows)
private def box27686_26_gram1534_run0 : Option (Grid 12) := box27686_26_gram1534_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1534_run0_eq : (box27686_26_gram1526_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031)) = box27686_26_gram1534_run0 := by decide +kernel

private theorem box27686_26_gram1534_run : box27686_26_gram1526_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031) = box27686_26_gram1534_run0 :=
  box27686_26_gram1534_run0_eq

private def box27686_26_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1534_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram1534_left : Option (Grid 12) := box27686_26_gram1534_leftRows.map Grid.ofRows
private theorem box27686_26_gram1534_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1534_run0 0 0 3 7 (84961771122275) false = box27686_26_gram1534_left := by decide +kernel

private def box27686_26_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1534_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram1534_right : Option (Grid 12) := box27686_26_gram1534_rightRows.map Grid.ofRows
private theorem box27686_26_gram1534_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1534_run0 0 0 3 7 (84961771122275) true = box27686_26_gram1534_right := by decide +kernel

private def box27686_26_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1534_left.bind (run row27686Orientation.signs 32 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a196718671762196b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a1762161758173975387a19541762161a581732173a65376539143635287a1405150313270632043a787a352738173a0735073a072607287a1a371537170313270))).map Grid.toRows)
private def box27686_26_gram1535_run0 : Option (Grid 12) := box27686_26_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1535_run0_eq : (box27686_26_gram1534_left.bind (run row27686Orientation.signs 32 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a196718671762196b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a1762161758173975387a19541762161a581732173a65376539143635287a1405150313270632043a787a352738173a0735073a072607287a1a371537170313270)) = box27686_26_gram1535_run0 := by decide +kernel

private def box27686_26_gram1535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1535_run0.bind (run row27686Orientation.signs 32 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a196718671762196b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a1))).map Grid.toRows)
private def box27686_26_gram1535_run32 : Option (Grid 12) := box27686_26_gram1535_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1535_run32_eq : (box27686_26_gram1535_run0.bind (run row27686Orientation.signs 32 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a196718671762196b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a1)) = box27686_26_gram1535_run32 := by decide +kernel

private def box27686_26_gram1535_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1535_run32.bind (run row27686Orientation.signs 32 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621))).map Grid.toRows)
private def box27686_26_gram1535_run64 : Option (Grid 12) := box27686_26_gram1535_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1535_run64_eq : (box27686_26_gram1535_run32.bind (run row27686Orientation.signs 32 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621)) = box27686_26_gram1535_run64 := by decide +kernel

private def box27686_26_gram1535_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1535_run64.bind (run row27686Orientation.signs 15 0x96b898b661758173807387a196718671762196b898b66175978381739671))).map Grid.toRows)
private def box27686_26_gram1535_run96 : Option (Grid 12) := box27686_26_gram1535_run96Rows.map Grid.ofRows
private theorem box27686_26_gram1535_run96_eq : (box27686_26_gram1535_run64.bind (run row27686Orientation.signs 15 0x96b898b661758173807387a196718671762196b898b66175978381739671)) = box27686_26_gram1535_run96 := by decide +kernel

private theorem box27686_26_gram1535_run : box27686_26_gram1534_left.bind (run row27686Orientation.signs 111 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a196718671762196b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a1762161758173975387a19541762161a581732173a65376539143635287a1405150313270632043a787a352738173a0735073a072607287a1a371537170313270) = box27686_26_gram1535_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a196718671762196b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a1762161758173975387a19541762161a581732173a65376539143635287a1405150313270632043a787a352738173a0735073a072607287a1a371537170313270 box27686_26_gram1535_run0_eq (run_from_eq row27686Orientation.signs 32 47 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a196718671762196b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a1 box27686_26_gram1535_run32_eq (run_from_eq row27686Orientation.signs 32 15 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621 box27686_26_gram1535_run64_eq (box27686_26_gram1535_run96_eq)))

private def box27686_26_gram1535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1535_run96 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1535_left : Option (Grid 12) := box27686_26_gram1535_leftRows.map Grid.ofRows
private theorem box27686_26_gram1535_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1535_run96 0 0 1 10 (101251313512862) false = box27686_26_gram1535_left := by decide +kernel

private def box27686_26_gram1535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1535_run96 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1535_right : Option (Grid 12) := box27686_26_gram1535_rightRows.map Grid.ofRows
private theorem box27686_26_gram1535_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1535_run96 0 0 1 10 (101251313512862) true = box27686_26_gram1535_right := by decide +kernel

private def box27686_26_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1535_left.bind (run row27686Orientation.signs 13 0x86b996b898b69671867176219840617587a175a184a184a08490))).map Grid.toRows)
private def box27686_26_gram1536_run0 : Option (Grid 12) := box27686_26_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1536_run0_eq : (box27686_26_gram1535_left.bind (run row27686Orientation.signs 13 0x86b996b898b69671867176219840617587a175a184a184a08490)) = box27686_26_gram1536_run0 := by decide +kernel

private theorem box27686_26_gram1536_run : box27686_26_gram1535_left.bind (run row27686Orientation.signs 13 0x86b996b898b69671867176219840617587a175a184a184a08490) = box27686_26_gram1536_run0 :=
  box27686_26_gram1536_run0_eq

def box27686_26_gram1536 : Tree 12 := .close 13 0x86b996b898b69671867176219840617587a175a184a184a08490
private theorem box27686_26_gram1536_checked : box27686_26_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1535_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1536_run (by decide +kernel)

private def box27686_26_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1535_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783975387a186716371537195417621984096b898b696756175978381738073975387a175a184a154a18671a471762184a084909830))).map Grid.toRows)
private def box27686_26_gram1537_run0 : Option (Grid 12) := box27686_26_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1537_run0_eq : (box27686_26_gram1535_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783975387a186716371537195417621984096b898b696756175978381738073975387a175a184a154a18671a471762184a084909830)) = box27686_26_gram1537_run0 := by decide +kernel

private theorem box27686_26_gram1537_run : box27686_26_gram1535_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783975387a186716371537195417621984096b898b696756175978381738073975387a175a184a154a18671a471762184a084909830) = box27686_26_gram1537_run0 :=
  box27686_26_gram1537_run0_eq

def box27686_26_gram1537 : Tree 12 := .close 32 0x63b996b8b39898b696759783975387a186716371537195417621984096b898b696756175978381738073975387a175a184a154a18671a471762184a084909830
private theorem box27686_26_gram1537_checked : box27686_26_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1535_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1537_run (by decide +kernel)

def box27686_26_gram1535 : Tree 12 := .split 111 0x96b898b661758173807387a196718671762196b898b6617597838173967186717621983096b898b661759783807387a1967186717621983096b898b697838173807387a196718671983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a196718671762196b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a1762161758173975387a19541762161a581732173a65376539143635287a1405150313270632043a787a352738173a0735073a072607287a1a371537170313270 1 10 (101251313512862) box27686_26_gram1536 box27686_26_gram1537
private theorem box27686_26_gram1535_checked : box27686_26_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1534_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1535_run box27686_26_gram1535_left_eq box27686_26_gram1535_right_eq box27686_26_gram1536_checked box27686_26_gram1537_checked

private def box27686_26_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1534_right.bind (run row27686Orientation.signs 17 0x6352527381732173637287a18471405150313270507376536372a072537170313270))).map Grid.toRows)
private def box27686_26_gram1538_run0 : Option (Grid 12) := box27686_26_gram1538_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1538_run0_eq : (box27686_26_gram1534_right.bind (run row27686Orientation.signs 17 0x6352527381732173637287a18471405150313270507376536372a072537170313270)) = box27686_26_gram1538_run0 := by decide +kernel

private theorem box27686_26_gram1538_run : box27686_26_gram1534_right.bind (run row27686Orientation.signs 17 0x6352527381732173637287a18471405150313270507376536372a072537170313270) = box27686_26_gram1538_run0 :=
  box27686_26_gram1538_run0_eq

private def box27686_26_gram1538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1538_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1538_left : Option (Grid 12) := box27686_26_gram1538_leftRows.map Grid.ofRows
private theorem box27686_26_gram1538_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1538_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1538_left := by decide +kernel

private def box27686_26_gram1538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1538_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1538_right : Option (Grid 12) := box27686_26_gram1538_rightRows.map Grid.ofRows
private theorem box27686_26_gram1538_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1538_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1538_right := by decide +kernel

private def box27686_26_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1538_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b861758073975387a184a18671405195417621617597838173914387a1762184a08490983043a761a58173a0738073a653765387a175a154a1a371))).map Grid.toRows)
private def box27686_26_gram1539_run0 : Option (Grid 12) := box27686_26_gram1539_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1539_run0_eq : (box27686_26_gram1538_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b861758073975387a184a18671405195417621617597838173914387a1762184a08490983043a761a58173a0738073a653765387a175a154a1a371)) = box27686_26_gram1539_run0 := by decide +kernel

private def box27686_26_gram1539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1539_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696718671))).map Grid.toRows)
private def box27686_26_gram1539_run32 : Option (Grid 12) := box27686_26_gram1539_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1539_run32_eq : (box27686_26_gram1539_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696718671)) = box27686_26_gram1539_run32 := by decide +kernel

private theorem box27686_26_gram1539_run : box27686_26_gram1538_left.bind (run row27686Orientation.signs 37 0x86b996b898b6967186717621984096b861758073975387a184a18671405195417621617597838173914387a1762184a08490983043a761a58173a0738073a653765387a175a154a1a371) = box27686_26_gram1539_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b6967186717621984096b861758073975387a184a18671405195417621617597838173914387a1762184a08490983043a761a58173a0738073a653765387a175a154a1a371 box27686_26_gram1539_run0_eq (box27686_26_gram1539_run32_eq)

def box27686_26_gram1539 : Tree 12 := .close 37 0x86b996b898b6967186717621984096b861758073975387a184a18671405195417621617597838173914387a1762184a08490983043a761a58173a0738073a653765387a175a154a1a371
private theorem box27686_26_gram1539_checked : box27686_26_gram1539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1538_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1539_run (by decide +kernel)

private def box27686_26_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1538_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a07380735073a653765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1540_run0 : Option (Grid 12) := box27686_26_gram1540_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1540_run0_eq : (box27686_26_gram1538_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a07380735073a653765387a175a154a1a471a371)) = box27686_26_gram1540_run0 := by decide +kernel

private def box27686_26_gram1540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1540_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b69671867163717621984086b996b89675617597838073))).map Grid.toRows)
private def box27686_26_gram1540_run32 : Option (Grid 12) := box27686_26_gram1540_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1540_run32_eq : (box27686_26_gram1540_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b69671867163717621984086b996b89675617597838073)) = box27686_26_gram1540_run32 := by decide +kernel

private theorem box27686_26_gram1540_run : box27686_26_gram1538_right.bind (run row27686Orientation.signs 47 0x63b996b8b39898b69671867163717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a07380735073a653765387a175a154a1a471a371) = box27686_26_gram1540_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b69671867163717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a07380735073a653765387a175a154a1a471a371 box27686_26_gram1540_run0_eq (box27686_26_gram1540_run32_eq)

def box27686_26_gram1540 : Tree 12 := .close 47 0x63b996b8b39898b69671867163717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a07380735073a653765387a175a154a1a471a371
private theorem box27686_26_gram1540_checked : box27686_26_gram1540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1538_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1540_run (by decide +kernel)

def box27686_26_gram1538 : Tree 12 := .split 17 0x6352527381732173637287a18471405150313270507376536372a072537170313270 1 10 (101251313512862) box27686_26_gram1539 box27686_26_gram1540
private theorem box27686_26_gram1538_checked : box27686_26_gram1538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1534_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1538_run box27686_26_gram1538_left_eq box27686_26_gram1538_right_eq box27686_26_gram1539_checked box27686_26_gram1540_checked

def box27686_26_gram1534 : Tree 12 := .split 4 0x547175a1a4717031 3 7 (84961771122275) box27686_26_gram1535 box27686_26_gram1538
private theorem box27686_26_gram1534_checked : box27686_26_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1526_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1534_run box27686_26_gram1534_left_eq box27686_26_gram1534_right_eq box27686_26_gram1535_checked box27686_26_gram1538_checked

def box27686_26_gram1526 : Tree 12 := .split 0 0x0 1 7 (-38946335238856) box27686_26_gram1527 box27686_26_gram1534
theorem box27686_26_gram1526_checked : box27686_26_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1525_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1526_run box27686_26_gram1526_left_eq box27686_26_gram1526_right_eq box27686_26_gram1527_checked box27686_26_gram1534_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
