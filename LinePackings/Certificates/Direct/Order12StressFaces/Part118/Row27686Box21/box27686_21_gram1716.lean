module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1702_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_21_gram1716_run0 : Option (Grid 12) := box27686_21_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1716_run0_eq : (box27686_21_gram1702_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_21_gram1716_run0 := by decide +kernel

private theorem box27686_21_gram1716_run : box27686_21_gram1702_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_21_gram1716_run0 :=
  box27686_21_gram1716_run0_eq

private def box27686_21_gram1716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1716_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1716_left : Option (Grid 12) := box27686_21_gram1716_leftRows.map Grid.ofRows
private theorem box27686_21_gram1716_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1716_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1716_left := by decide +kernel

private def box27686_21_gram1716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1716_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1716_right : Option (Grid 12) := box27686_21_gram1716_rightRows.map Grid.ofRows
private theorem box27686_21_gram1716_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1716_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1716_right := by decide +kernel

private def box27686_21_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1716_left.bind (run row27686Orientation.signs 5 0x40313270a07243717031))).map Grid.toRows)
private def box27686_21_gram1717_run0 : Option (Grid 12) := box27686_21_gram1717_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1717_run0_eq : (box27686_21_gram1716_left.bind (run row27686Orientation.signs 5 0x40313270a07243717031)) = box27686_21_gram1717_run0 := by decide +kernel

private theorem box27686_21_gram1717_run : box27686_21_gram1716_left.bind (run row27686Orientation.signs 5 0x40313270a07243717031) = box27686_21_gram1717_run0 :=
  box27686_21_gram1717_run0_eq

private def box27686_21_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1717_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1717_left : Option (Grid 12) := box27686_21_gram1717_leftRows.map Grid.ofRows
private theorem box27686_21_gram1717_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1717_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1717_left := by decide +kernel

private def box27686_21_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1717_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1717_right : Option (Grid 12) := box27686_21_gram1717_rightRows.map Grid.ofRows
private theorem box27686_21_gram1717_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1717_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1717_right := by decide +kernel

private def box27686_21_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1717_left.bind (run row27686Orientation.signs 10 0x705150315471537184a787a3507375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1718_run0 : Option (Grid 12) := box27686_21_gram1718_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1718_run0_eq : (box27686_21_gram1717_left.bind (run row27686Orientation.signs 10 0x705150315471537184a787a3507375a1a471a371)) = box27686_21_gram1718_run0 := by decide +kernel

private theorem box27686_21_gram1718_run : box27686_21_gram1717_left.bind (run row27686Orientation.signs 10 0x705150315471537184a787a3507375a1a471a371) = box27686_21_gram1718_run0 :=
  box27686_21_gram1718_run0_eq

private def box27686_21_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1718_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1718_left : Option (Grid 12) := box27686_21_gram1718_leftRows.map Grid.ofRows
private theorem box27686_21_gram1718_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1718_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1718_left := by decide +kernel

private def box27686_21_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1718_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1718_right : Option (Grid 12) := box27686_21_gram1718_rightRows.map Grid.ofRows
private theorem box27686_21_gram1718_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1718_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1718_right := by decide +kernel

private def box27686_21_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1718_left.bind (run row27686Orientation.signs 32 0x98b698a3a983a3829671867182617621984086b996b896756175a2738073975387a196719571954197318621762184a03270a940984061a5849381938273217380739753a65376539143635287a1705195415031403198a084a03270a940632043a787a35273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1719_run0 : Option (Grid 12) := box27686_21_gram1719_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1719_run0_eq : (box27686_21_gram1718_left.bind (run row27686Orientation.signs 32 0x98b698a3a983a3829671867182617621984086b996b896756175a2738073975387a196719571954197318621762184a03270a940984061a5849381938273217380739753a65376539143635287a1705195415031403198a084a03270a940632043a787a35273a07380739143a0726072a3715371437170313270)) = box27686_21_gram1719_run0 := by decide +kernel

private def box27686_21_gram1719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1719_run0.bind (run row27686Orientation.signs 29 0x98b698a3a983a3829671867182617621984086b996b896756175a2738073975387a196719571954197318621762184a03270a940984061a58493))).map Grid.toRows)
private def box27686_21_gram1719_run32 : Option (Grid 12) := box27686_21_gram1719_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1719_run32_eq : (box27686_21_gram1719_run0.bind (run row27686Orientation.signs 29 0x98b698a3a983a3829671867182617621984086b996b896756175a2738073975387a196719571954197318621762184a03270a940984061a58493)) = box27686_21_gram1719_run32 := by decide +kernel

private theorem box27686_21_gram1719_run : box27686_21_gram1718_left.bind (run row27686Orientation.signs 61 0x98b698a3a983a3829671867182617621984086b996b896756175a2738073975387a196719571954197318621762184a03270a940984061a5849381938273217380739753a65376539143635287a1705195415031403198a084a03270a940632043a787a35273a07380739143a0726072a3715371437170313270) = box27686_21_gram1719_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x98b698a3a983a3829671867182617621984086b996b896756175a2738073975387a196719571954197318621762184a03270a940984061a5849381938273217380739753a65376539143635287a1705195415031403198a084a03270a940632043a787a35273a07380739143a0726072a3715371437170313270 box27686_21_gram1719_run0_eq (box27686_21_gram1719_run32_eq)

def box27686_21_gram1719 : Tree 12 := .close 61 0x98b698a3a983a3829671867182617621984086b996b896756175a2738073975387a196719571954197318621762184a03270a940984061a5849381938273217380739753a65376539143635287a1705195415031403198a084a03270a940632043a787a35273a07380739143a0726072a3715371437170313270
private theorem box27686_21_gram1719_checked : box27686_21_gram1719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1718_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1719_run (by decide +kernel)

private def box27686_21_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1718_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b896756175967186217621984061a59571a62184a061a58073a653765363529541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031))).map Grid.toRows)
private def box27686_21_gram1720_run0 : Option (Grid 12) := box27686_21_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1720_run0_eq : (box27686_21_gram1718_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b896756175967186217621984061a59571a62184a061a58073a653765363529541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031)) = box27686_21_gram1720_run0 := by decide +kernel

private def box27686_21_gram1720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1720_run0.bind (run row27686Orientation.signs 19 0x6082807260727681608186718261762186b996b896756175967186217621984061a59571a621))).map Grid.toRows)
private def box27686_21_gram1720_run32 : Option (Grid 12) := box27686_21_gram1720_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1720_run32_eq : (box27686_21_gram1720_run0.bind (run row27686Orientation.signs 19 0x6082807260727681608186718261762186b996b896756175967186217621984061a59571a621)) = box27686_21_gram1720_run32 := by decide +kernel

private theorem box27686_21_gram1720_run : box27686_21_gram1718_right.bind (run row27686Orientation.signs 51 0x6082807260727681608186718261762186b996b896756175967186217621984061a59571a62184a061a58073a653765363529541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031) = box27686_21_gram1720_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x6082807260727681608186718261762186b996b896756175967186217621984061a59571a62184a061a58073a653765363529541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031 box27686_21_gram1720_run0_eq (box27686_21_gram1720_run32_eq)

def box27686_21_gram1720 : Tree 12 := .close 51 0x6082807260727681608186718261762186b996b896756175967186217621984061a59571a62184a061a58073a653765363529541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031
private theorem box27686_21_gram1720_checked : box27686_21_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1718_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1720_run (by decide +kernel)

def box27686_21_gram1718 : Tree 12 := .split 10 0x705150315471537184a787a3507375a1a471a371 3 7 (83264449919583) box27686_21_gram1719 box27686_21_gram1720
private theorem box27686_21_gram1718_checked : box27686_21_gram1718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1717_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1718_run box27686_21_gram1718_left_eq box27686_21_gram1718_right_eq box27686_21_gram1719_checked box27686_21_gram1720_checked

private def box27686_21_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1717_right.bind (run row27686Orientation.signs 32 0x617576216175762161a521737653a62132a061a5a62121a761a5a2732173a653635232a06372a05170519541503132a0a273527376a25471537132a032a787a3a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram1721_run0 : Option (Grid 12) := box27686_21_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1721_run0_eq : (box27686_21_gram1717_right.bind (run row27686Orientation.signs 32 0x617576216175762161a521737653a62132a061a5a62121a761a5a2732173a653635232a06372a05170519541503132a0a273527376a25471537132a032a787a3a273a073507387a175a1a471a371)) = box27686_21_gram1721_run0 := by decide +kernel

private def box27686_21_gram1721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1721_run0.bind (run row27686Orientation.signs 7 0x617576216175762161a521737653))).map Grid.toRows)
private def box27686_21_gram1721_run32 : Option (Grid 12) := box27686_21_gram1721_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1721_run32_eq : (box27686_21_gram1721_run0.bind (run row27686Orientation.signs 7 0x617576216175762161a521737653)) = box27686_21_gram1721_run32 := by decide +kernel

private theorem box27686_21_gram1721_run : box27686_21_gram1717_right.bind (run row27686Orientation.signs 39 0x617576216175762161a521737653a62132a061a5a62121a761a5a2732173a653635232a06372a05170519541503132a0a273527376a25471537132a032a787a3a273a073507387a175a1a471a371) = box27686_21_gram1721_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x617576216175762161a521737653a62132a061a5a62121a761a5a2732173a653635232a06372a05170519541503132a0a273527376a25471537132a032a787a3a273a073507387a175a1a471a371 box27686_21_gram1721_run0_eq (box27686_21_gram1721_run32_eq)

private def box27686_21_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1721_run32 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1721_left : Option (Grid 12) := box27686_21_gram1721_leftRows.map Grid.ofRows
private theorem box27686_21_gram1721_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1721_run32 0 0 3 7 (83264449919583) false = box27686_21_gram1721_left := by decide +kernel

private def box27686_21_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1721_run32 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1721_right : Option (Grid 12) := box27686_21_gram1721_rightRows.map Grid.ofRows
private theorem box27686_21_gram1721_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1721_run32 0 0 3 7 (83264449919583) true = box27686_21_gram1721_right := by decide +kernel

private def box27686_21_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1721_left.bind (run row27686Orientation.signs 32 0x8621213086b996b821a798b661758193a273827396718671826197318621762198a032a0a940213032a721a787a3a2738273a0738073975395439143a072a371537143717031))).map Grid.toRows)
private def box27686_21_gram1722_run0 : Option (Grid 12) := box27686_21_gram1722_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1722_run0_eq : (box27686_21_gram1721_left.bind (run row27686Orientation.signs 32 0x8621213086b996b821a798b661758193a273827396718671826197318621762198a032a0a940213032a721a787a3a2738273a0738073975395439143a072a371537143717031)) = box27686_21_gram1722_run0 := by decide +kernel

private def box27686_21_gram1722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1722_run0.bind (run row27686Orientation.signs 3 0x8621213086b9))).map Grid.toRows)
private def box27686_21_gram1722_run32 : Option (Grid 12) := box27686_21_gram1722_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1722_run32_eq : (box27686_21_gram1722_run0.bind (run row27686Orientation.signs 3 0x8621213086b9)) = box27686_21_gram1722_run32 := by decide +kernel

private theorem box27686_21_gram1722_run : box27686_21_gram1721_left.bind (run row27686Orientation.signs 35 0x8621213086b996b821a798b661758193a273827396718671826197318621762198a032a0a940213032a721a787a3a2738273a0738073975395439143a072a371537143717031) = box27686_21_gram1722_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8621213086b996b821a798b661758193a273827396718671826197318621762198a032a0a940213032a721a787a3a2738273a0738073975395439143a072a371537143717031 box27686_21_gram1722_run0_eq (box27686_21_gram1722_run32_eq)

def box27686_21_gram1722 : Tree 12 := .close 35 0x8621213086b996b821a798b661758193a273827396718671826197318621762198a032a0a940213032a721a787a3a2738273a0738073975395439143a072a371537143717031
private theorem box27686_21_gram1722_checked : box27686_21_gram1722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1721_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1722_run (by decide +kernel)

private def box27686_21_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1721_right.bind (run row27686Orientation.signs 19 0x86b996b898b696718671762198a0a9409740213032a787a38073975395439143a37153714371))).map Grid.toRows)
private def box27686_21_gram1723_run0 : Option (Grid 12) := box27686_21_gram1723_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1723_run0_eq : (box27686_21_gram1721_right.bind (run row27686Orientation.signs 19 0x86b996b898b696718671762198a0a9409740213032a787a38073975395439143a37153714371)) = box27686_21_gram1723_run0 := by decide +kernel

private theorem box27686_21_gram1723_run : box27686_21_gram1721_right.bind (run row27686Orientation.signs 19 0x86b996b898b696718671762198a0a9409740213032a787a38073975395439143a37153714371) = box27686_21_gram1723_run0 :=
  box27686_21_gram1723_run0_eq

def box27686_21_gram1723 : Tree 12 := .close 19 0x86b996b898b696718671762198a0a9409740213032a787a38073975395439143a37153714371
private theorem box27686_21_gram1723_checked : box27686_21_gram1723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1721_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1723_run (by decide +kernel)

def box27686_21_gram1721 : Tree 12 := .split 39 0x617576216175762161a521737653a62132a061a5a62121a761a5a2732173a653635232a06372a05170519541503132a0a273527376a25471537132a032a787a3a273a073507387a175a1a471a371 3 7 (83264449919583) box27686_21_gram1722 box27686_21_gram1723
private theorem box27686_21_gram1721_checked : box27686_21_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1717_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1721_run box27686_21_gram1721_left_eq box27686_21_gram1721_right_eq box27686_21_gram1722_checked box27686_21_gram1723_checked

def box27686_21_gram1717 : Tree 12 := .split 5 0x40313270a07243717031 1 10 (127832457398717) box27686_21_gram1718 box27686_21_gram1721
private theorem box27686_21_gram1717_checked : box27686_21_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1716_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1717_run box27686_21_gram1717_left_eq box27686_21_gram1717_right_eq box27686_21_gram1718_checked box27686_21_gram1721_checked

private def box27686_21_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1716_right.bind (run row27686Orientation.signs 16 0x954132a06320a2732173537140313270a073a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_21_gram1724_run0 : Option (Grid 12) := box27686_21_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1724_run0_eq : (box27686_21_gram1716_right.bind (run row27686Orientation.signs 16 0x954132a06320a2732173537140313270a073a072607275a15471a37143717031)) = box27686_21_gram1724_run0 := by decide +kernel

private theorem box27686_21_gram1724_run : box27686_21_gram1716_right.bind (run row27686Orientation.signs 16 0x954132a06320a2732173537140313270a073a072607275a15471a37143717031) = box27686_21_gram1724_run0 :=
  box27686_21_gram1724_run0_eq

private def box27686_21_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1724_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1724_left : Option (Grid 12) := box27686_21_gram1724_leftRows.map Grid.ofRows
private theorem box27686_21_gram1724_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1724_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1724_left := by decide +kernel

private def box27686_21_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1724_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1724_right : Option (Grid 12) := box27686_21_gram1724_rightRows.map Grid.ofRows
private theorem box27686_21_gram1724_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1724_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1724_right := by decide +kernel

private def box27686_21_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1724_left.bind (run row27686Orientation.signs 23 0x6175762161757621217332a021a761a5a273a65376536352537132a087a3a2735273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1725_run0 : Option (Grid 12) := box27686_21_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1725_run0_eq : (box27686_21_gram1724_left.bind (run row27686Orientation.signs 23 0x6175762161757621217332a021a761a5a273a65376536352537132a087a3a2735273a07387a175a154a1a471a371)) = box27686_21_gram1725_run0 := by decide +kernel

private theorem box27686_21_gram1725_run : box27686_21_gram1724_left.bind (run row27686Orientation.signs 23 0x6175762161757621217332a021a761a5a273a65376536352537132a087a3a2735273a07387a175a154a1a471a371) = box27686_21_gram1725_run0 :=
  box27686_21_gram1725_run0_eq

private def box27686_21_gram1725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1725_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1725_left : Option (Grid 12) := box27686_21_gram1725_leftRows.map Grid.ofRows
private theorem box27686_21_gram1725_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1725_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1725_left := by decide +kernel

private def box27686_21_gram1725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1725_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1725_right : Option (Grid 12) := box27686_21_gram1725_rightRows.map Grid.ofRows
private theorem box27686_21_gram1725_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1725_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1725_right := by decide +kernel

private def box27686_21_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1725_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675975386719541762198a0a940974096b86175817321738073914386714031762132a0984084a743a787a3a27381732173a0738073a072a3717031))).map Grid.toRows)
private def box27686_21_gram1726_run0 : Option (Grid 12) := box27686_21_gram1726_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1726_run0_eq : (box27686_21_gram1725_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675975386719541762198a0a940974096b86175817321738073914386714031762132a0984084a743a787a3a27381732173a0738073a072a3717031)) = box27686_21_gram1726_run0 := by decide +kernel

private def box27686_21_gram1726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1726_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_21_gram1726_run32 : Option (Grid 12) := box27686_21_gram1726_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1726_run32_eq : (box27686_21_gram1726_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_21_gram1726_run32 := by decide +kernel

private theorem box27686_21_gram1726_run : box27686_21_gram1725_left.bind (run row27686Orientation.signs 33 0x86b996b898b69675975386719541762198a0a940974096b86175817321738073914386714031762132a0984084a743a787a3a27381732173a0738073a072a3717031) = box27686_21_gram1726_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b69675975386719541762198a0a940974096b86175817321738073914386714031762132a0984084a743a787a3a27381732173a0738073a072a3717031 box27686_21_gram1726_run0_eq (box27686_21_gram1726_run32_eq)

def box27686_21_gram1726 : Tree 12 := .close 33 0x86b996b898b69675975386719541762198a0a940974096b86175817321738073914386714031762132a0984084a743a787a3a27381732173a0738073a072a3717031
private theorem box27686_21_gram1726_checked : box27686_21_gram1726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1725_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1726_run (by decide +kernel)

private def box27686_21_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1725_right.bind (run row27686Orientation.signs 22 0x86b996b898b69675975386719541762198a0a9409740213032a787a38173a07380739143a072a37143717031))).map Grid.toRows)
private def box27686_21_gram1727_run0 : Option (Grid 12) := box27686_21_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1727_run0_eq : (box27686_21_gram1725_right.bind (run row27686Orientation.signs 22 0x86b996b898b69675975386719541762198a0a9409740213032a787a38173a07380739143a072a37143717031)) = box27686_21_gram1727_run0 := by decide +kernel

private theorem box27686_21_gram1727_run : box27686_21_gram1725_right.bind (run row27686Orientation.signs 22 0x86b996b898b69675975386719541762198a0a9409740213032a787a38173a07380739143a072a37143717031) = box27686_21_gram1727_run0 :=
  box27686_21_gram1727_run0_eq

def box27686_21_gram1727 : Tree 12 := .close 22 0x86b996b898b69675975386719541762198a0a9409740213032a787a38173a07380739143a072a37143717031
private theorem box27686_21_gram1727_checked : box27686_21_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1725_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1727_run (by decide +kernel)

def box27686_21_gram1725 : Tree 12 := .split 23 0x6175762161757621217332a021a761a5a273a65376536352537132a087a3a2735273a07387a175a154a1a471a371 3 7 (83264449919583) box27686_21_gram1726 box27686_21_gram1727
private theorem box27686_21_gram1725_checked : box27686_21_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1724_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1725_run box27686_21_gram1725_left_eq box27686_21_gram1725_right_eq box27686_21_gram1726_checked box27686_21_gram1727_checked

private def box27686_21_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1724_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637587a385a38573a372a271954185417621a321984097402130321084a721a761a587a380a3a2739753a6539143a37263525371a2715341403132a095402130321043a732a721a7a2735273a073507387a175a154a180a150a1a471a371))).map Grid.toRows)
private def box27686_21_gram1728_run0 : Option (Grid 12) := box27686_21_gram1728_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1728_run0_eq : (box27686_21_gram1724_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637587a385a38573a372a271954185417621a321984097402130321084a721a761a587a380a3a2739753a6539143a37263525371a2715341403132a095402130321043a732a721a7a2735273a073507387a175a154a180a150a1a471a371)) = box27686_21_gram1728_run0 := by decide +kernel

private def box27686_21_gram1728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1728_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696758675637587a385a38573a372a271954185417621a321984097402130321084a7))).map Grid.toRows)
private def box27686_21_gram1728_run32 : Option (Grid 12) := box27686_21_gram1728_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1728_run32_eq : (box27686_21_gram1728_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696758675637587a385a38573a372a271954185417621a321984097402130321084a7)) = box27686_21_gram1728_run32 := by decide +kernel

private theorem box27686_21_gram1728_run : box27686_21_gram1724_right.bind (run row27686Orientation.signs 53 0x63b996b8b39898b696758675637587a385a38573a372a271954185417621a321984097402130321084a721a761a587a380a3a2739753a6539143a37263525371a2715341403132a095402130321043a732a721a7a2735273a073507387a175a154a180a150a1a471a371) = box27686_21_gram1728_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b696758675637587a385a38573a372a271954185417621a321984097402130321084a721a761a587a380a3a2739753a6539143a37263525371a2715341403132a095402130321043a732a721a7a2735273a073507387a175a154a180a150a1a471a371 box27686_21_gram1728_run0_eq (box27686_21_gram1728_run32_eq)

def box27686_21_gram1728 : Tree 12 := .close 53 0x63b996b8b39898b696758675637587a385a38573a372a271954185417621a321984097402130321084a721a761a587a380a3a2739753a6539143a37263525371a2715341403132a095402130321043a732a721a7a2735273a073507387a175a154a180a150a1a471a371
private theorem box27686_21_gram1728_checked : box27686_21_gram1728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1724_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1728_run (by decide +kernel)

def box27686_21_gram1724 : Tree 12 := .split 16 0x954132a06320a2732173537140313270a073a072607275a15471a37143717031 1 10 (127832457398717) box27686_21_gram1725 box27686_21_gram1728
private theorem box27686_21_gram1724_checked : box27686_21_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1716_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1724_run box27686_21_gram1724_left_eq box27686_21_gram1724_right_eq box27686_21_gram1725_checked box27686_21_gram1728_checked

def box27686_21_gram1716 : Tree 12 := .split 2 0x43a7a371 1 7 (-36381919437511) box27686_21_gram1717 box27686_21_gram1724
theorem box27686_21_gram1716_checked : box27686_21_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1702_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1716_run box27686_21_gram1716_left_eq box27686_21_gram1716_right_eq box27686_21_gram1717_checked box27686_21_gram1724_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
