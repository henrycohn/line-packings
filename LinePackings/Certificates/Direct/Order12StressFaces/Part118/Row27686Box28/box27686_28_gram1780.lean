module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1779_left.bind (run row27686Orientation.signs 3 0x75a1a4713271))).map Grid.toRows)
private def box27686_28_gram1780_run0 : Option (Grid 12) := box27686_28_gram1780_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1780_run0_eq : (box27686_28_gram1779_left.bind (run row27686Orientation.signs 3 0x75a1a4713271)) = box27686_28_gram1780_run0 := by decide +kernel

private theorem box27686_28_gram1780_run : box27686_28_gram1779_left.bind (run row27686Orientation.signs 3 0x75a1a4713271) = box27686_28_gram1780_run0 :=
  box27686_28_gram1780_run0_eq

private def box27686_28_gram1780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1780_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1780_left : Option (Grid 12) := box27686_28_gram1780_leftRows.map Grid.ofRows
private theorem box27686_28_gram1780_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1780_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1780_left := by decide +kernel

private def box27686_28_gram1780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1780_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1780_right : Option (Grid 12) := box27686_28_gram1780_rightRows.map Grid.ofRows
private theorem box27686_28_gram1780_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1780_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1780_right := by decide +kernel

private def box27686_28_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1780_left.bind (run row27686Orientation.signs 16 0x9840a081a27184a021a0849091738173807387a1a27132702130a073a3717031))).map Grid.toRows)
private def box27686_28_gram1781_run0 : Option (Grid 12) := box27686_28_gram1781_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1781_run0_eq : (box27686_28_gram1780_left.bind (run row27686Orientation.signs 16 0x9840a081a27184a021a0849091738173807387a1a27132702130a073a3717031)) = box27686_28_gram1781_run0 := by decide +kernel

private theorem box27686_28_gram1781_run : box27686_28_gram1780_left.bind (run row27686Orientation.signs 16 0x9840a081a27184a021a0849091738173807387a1a27132702130a073a3717031) = box27686_28_gram1781_run0 :=
  box27686_28_gram1781_run0_eq

private def box27686_28_gram1781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1781_run0 0 0 1 10 (90779292159760) false).map Grid.toRows)
private def box27686_28_gram1781_left : Option (Grid 12) := box27686_28_gram1781_leftRows.map Grid.ofRows
private theorem box27686_28_gram1781_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1781_run0 0 0 1 10 (90779292159760) false = box27686_28_gram1781_left := by decide +kernel

private def box27686_28_gram1781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1781_run0 0 0 1 10 (90779292159760) true).map Grid.toRows)
private def box27686_28_gram1781_right : Option (Grid 12) := box27686_28_gram1781_rightRows.map Grid.ofRows
private theorem box27686_28_gram1781_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1781_run0 0 0 1 10 (90779292159760) true = box27686_28_gram1781_right := by decide +kernel

private def box27686_28_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1781_left.bind (run row27686Orientation.signs 32 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081a271527184a092a021a0a940984096b891748193978387a1a0814081a27185419031862184a082a021a09840917481939783827391738173807376536372615287a152a1a08163715371a27152719031403121a0849043a761a5a6759174a983978391838173a07380737653637287a175a184a154a1a081a471a371a27121a0))).map Grid.toRows)
private def box27686_28_gram1782_run0 : Option (Grid 12) := box27686_28_gram1782_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1782_run0_eq : (box27686_28_gram1781_left.bind (run row27686Orientation.signs 32 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081a271527184a092a021a0a940984096b891748193978387a1a0814081a27185419031862184a082a021a09840917481939783827391738173807376536372615287a152a1a08163715371a27152719031403121a0849043a761a5a6759174a983978391838173a07380737653637287a175a184a154a1a081a471a371a27121a0)) = box27686_28_gram1782_run0 := by decide +kernel

private def box27686_28_gram1782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1782_run0.bind (run row27686Orientation.signs 32 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081a271527184a092a021a0a940984096b891748193978387a1a0814081a27185419031862184a082a021a098409174819397838273917381738073765363726152))).map Grid.toRows)
private def box27686_28_gram1782_run32 : Option (Grid 12) := box27686_28_gram1782_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1782_run32_eq : (box27686_28_gram1782_run0.bind (run row27686Orientation.signs 32 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081a271527184a092a021a0a940984096b891748193978387a1a0814081a27185419031862184a082a021a098409174819397838273917381738073765363726152)) = box27686_28_gram1782_run32 := by decide +kernel

private def box27686_28_gram1782_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1782_run32.bind (run row27686Orientation.signs 26 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081))).map Grid.toRows)
private def box27686_28_gram1782_run64 : Option (Grid 12) := box27686_28_gram1782_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1782_run64_eq : (box27686_28_gram1782_run32.bind (run row27686Orientation.signs 26 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081)) = box27686_28_gram1782_run64 := by decide +kernel

private theorem box27686_28_gram1782_run : box27686_28_gram1781_left.bind (run row27686Orientation.signs 90 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081a271527184a092a021a0a940984096b891748193978387a1a0814081a27185419031862184a082a021a09840917481939783827391738173807376536372615287a152a1a08163715371a27152719031403121a0849043a761a5a6759174a983978391838173a07380737653637287a175a184a154a1a081a471a371a27121a0) = box27686_28_gram1782_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081a271527184a092a021a0a940984096b891748193978387a1a0814081a27185419031862184a082a021a09840917481939783827391738173807376536372615287a152a1a08163715371a27152719031403121a0849043a761a5a6759174a983978391838173a07380737653637287a175a184a154a1a081a471a371a27121a0 box27686_28_gram1782_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081a271527184a092a021a0a940984096b891748193978387a1a0814081a27185419031862184a082a021a098409174819397838273917381738073765363726152 box27686_28_gram1782_run32_eq (box27686_28_gram1782_run64_eq))

def box27686_28_gram1782 : Tree 12 := .close 90 0x98b6967586759783975385417621984096b8867561758673817395418541762121a0849076926372615287a185a152a1a0814081a271527184a092a021a0a940984096b891748193978387a1a0814081a27185419031862184a082a021a09840917481939783827391738173807376536372615287a152a1a08163715371a27152719031403121a0849043a761a5a6759174a983978391838173a07380737653637287a175a184a154a1a081a471a371a27121a0
private theorem box27686_28_gram1782_checked : box27686_28_gram1782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1781_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1782_run (by decide +kernel)

private def box27686_28_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1781_right.bind (run row27686Orientation.signs 24 0x637276536372765363727653637252a121a076536372a27121a0765363725371a271403121a043a7a07375a1a471a371))).map Grid.toRows)
private def box27686_28_gram1783_run0 : Option (Grid 12) := box27686_28_gram1783_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1783_run0_eq : (box27686_28_gram1781_right.bind (run row27686Orientation.signs 24 0x637276536372765363727653637252a121a076536372a27121a0765363725371a271403121a043a7a07375a1a471a371)) = box27686_28_gram1783_run0 := by decide +kernel

private theorem box27686_28_gram1783_run : box27686_28_gram1781_right.bind (run row27686Orientation.signs 24 0x637276536372765363727653637252a121a076536372a27121a0765363725371a271403121a043a7a07375a1a471a371) = box27686_28_gram1783_run0 :=
  box27686_28_gram1783_run0_eq

private def box27686_28_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1783_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram1783_left : Option (Grid 12) := box27686_28_gram1783_leftRows.map Grid.ofRows
private theorem box27686_28_gram1783_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1783_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram1783_left := by decide +kernel

private def box27686_28_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1783_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram1783_right : Option (Grid 12) := box27686_28_gram1783_rightRows.map Grid.ofRows
private theorem box27686_28_gram1783_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1783_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram1783_right := by decide +kernel

private def box27686_28_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1783_left.bind (run row27686Orientation.signs 31 0x98b696a586a5a675984385a1a621762184a021a06175a9749574a983978385738173a07380736152763287a175a154a1a471a37163714371a27132717031))).map Grid.toRows)
private def box27686_28_gram1784_run0 : Option (Grid 12) := box27686_28_gram1784_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1784_run0_eq : (box27686_28_gram1783_left.bind (run row27686Orientation.signs 31 0x98b696a586a5a675984385a1a621762184a021a06175a9749574a983978385738173a07380736152763287a175a154a1a471a37163714371a27132717031)) = box27686_28_gram1784_run0 := by decide +kernel

private theorem box27686_28_gram1784_run : box27686_28_gram1783_left.bind (run row27686Orientation.signs 31 0x98b696a586a5a675984385a1a621762184a021a06175a9749574a983978385738173a07380736152763287a175a154a1a471a37163714371a27132717031) = box27686_28_gram1784_run0 :=
  box27686_28_gram1784_run0_eq

def box27686_28_gram1784 : Tree 12 := .close 31 0x98b696a586a5a675984385a1a621762184a021a06175a9749574a983978385738173a07380736152763287a175a154a1a471a37163714371a27132717031
private theorem box27686_28_gram1784_checked : box27686_28_gram1784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1783_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1784_run (by decide +kernel)

private def box27686_28_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1783_right.bind (run row27686Orientation.signs 32 0x816086b960a996b8967586756175819397838673807397539843914387a185a195418541a621762184a021a0a94043a761a5a675617584938193a9838173a0738073a653765391439043a0726072635287a175a154a1a471a371637153714371a27152717031))).map Grid.toRows)
private def box27686_28_gram1785_run0 : Option (Grid 12) := box27686_28_gram1785_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1785_run0_eq : (box27686_28_gram1783_right.bind (run row27686Orientation.signs 32 0x816086b960a996b8967586756175819397838673807397539843914387a185a195418541a621762184a021a0a94043a761a5a675617584938193a9838173a0738073a653765391439043a0726072635287a175a154a1a471a371637153714371a27152717031)) = box27686_28_gram1785_run0 := by decide +kernel

private def box27686_28_gram1785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1785_run0.bind (run row27686Orientation.signs 19 0x816086b960a996b8967586756175819397838673807397539843914387a185a195418541a621))).map Grid.toRows)
private def box27686_28_gram1785_run32 : Option (Grid 12) := box27686_28_gram1785_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1785_run32_eq : (box27686_28_gram1785_run0.bind (run row27686Orientation.signs 19 0x816086b960a996b8967586756175819397838673807397539843914387a185a195418541a621)) = box27686_28_gram1785_run32 := by decide +kernel

private theorem box27686_28_gram1785_run : box27686_28_gram1783_right.bind (run row27686Orientation.signs 51 0x816086b960a996b8967586756175819397838673807397539843914387a185a195418541a621762184a021a0a94043a761a5a675617584938193a9838173a0738073a653765391439043a0726072635287a175a154a1a471a371637153714371a27152717031) = box27686_28_gram1785_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x816086b960a996b8967586756175819397838673807397539843914387a185a195418541a621762184a021a0a94043a761a5a675617584938193a9838173a0738073a653765391439043a0726072635287a175a154a1a471a371637153714371a27152717031 box27686_28_gram1785_run0_eq (box27686_28_gram1785_run32_eq)

def box27686_28_gram1785 : Tree 12 := .close 51 0x816086b960a996b8967586756175819397838673807397539843914387a185a195418541a621762184a021a0a94043a761a5a675617584938193a9838173a0738073a653765391439043a0726072635287a175a154a1a471a371637153714371a27152717031
private theorem box27686_28_gram1785_checked : box27686_28_gram1785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1783_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1785_run (by decide +kernel)

def box27686_28_gram1783 : Tree 12 := .split 24 0x637276536372765363727653637252a121a076536372a27121a0765363725371a271403121a043a7a07375a1a471a371 1 7 (-45441405010381) box27686_28_gram1784 box27686_28_gram1785
private theorem box27686_28_gram1783_checked : box27686_28_gram1783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1781_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1783_run box27686_28_gram1783_left_eq box27686_28_gram1783_right_eq box27686_28_gram1784_checked box27686_28_gram1785_checked

def box27686_28_gram1781 : Tree 12 := .split 16 0x9840a081a27184a021a0849091738173807387a1a27132702130a073a3717031 1 10 (90779292159760) box27686_28_gram1782 box27686_28_gram1783
private theorem box27686_28_gram1781_checked : box27686_28_gram1781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1780_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1781_run box27686_28_gram1781_left_eq box27686_28_gram1781_right_eq box27686_28_gram1782_checked box27686_28_gram1783_checked

private def box27686_28_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1780_right.bind (run row27686Orientation.signs 27 0x9840917381737653637287a1a081a27184a084908173807387a12130403184a0327043a7a07380736072a37153714371327187317031))).map Grid.toRows)
private def box27686_28_gram1786_run0 : Option (Grid 12) := box27686_28_gram1786_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1786_run0_eq : (box27686_28_gram1780_right.bind (run row27686Orientation.signs 27 0x9840917381737653637287a1a081a27184a084908173807387a12130403184a0327043a7a07380736072a37153714371327187317031)) = box27686_28_gram1786_run0 := by decide +kernel

private theorem box27686_28_gram1786_run : box27686_28_gram1780_right.bind (run row27686Orientation.signs 27 0x9840917381737653637287a1a081a27184a084908173807387a12130403184a0327043a7a07380736072a37153714371327187317031) = box27686_28_gram1786_run0 :=
  box27686_28_gram1786_run0_eq

private def box27686_28_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1786_run0 0 0 1 10 (90779292159760) false).map Grid.toRows)
private def box27686_28_gram1786_left : Option (Grid 12) := box27686_28_gram1786_leftRows.map Grid.ofRows
private theorem box27686_28_gram1786_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1786_run0 0 0 1 10 (90779292159760) false = box27686_28_gram1786_left := by decide +kernel

private def box27686_28_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1786_run0 0 0 1 10 (90779292159760) true).map Grid.toRows)
private def box27686_28_gram1786_right : Option (Grid 12) := box27686_28_gram1786_rightRows.map Grid.ofRows
private theorem box27686_28_gram1786_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1786_run0 0 0 1 10 (90779292159760) true = box27686_28_gram1786_right := by decide +kernel

private def box27686_28_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1786_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967586756175978381738073975387a185a15371954185418621762121a0984061a5a6759183908382738173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0))).map Grid.toRows)
private def box27686_28_gram1787_run0 : Option (Grid 12) := box27686_28_gram1787_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1787_run0_eq : (box27686_28_gram1786_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967586756175978381738073975387a185a15371954185418621762121a0984061a5a6759183908382738173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0)) = box27686_28_gram1787_run0 := by decide +kernel

private def box27686_28_gram1787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1787_run0.bind (run row27686Orientation.signs 10 0x70627681608186b996b896758675617597838173))).map Grid.toRows)
private def box27686_28_gram1787_run32 : Option (Grid 12) := box27686_28_gram1787_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1787_run32_eq : (box27686_28_gram1787_run0.bind (run row27686Orientation.signs 10 0x70627681608186b996b896758675617597838173)) = box27686_28_gram1787_run32 := by decide +kernel

private theorem box27686_28_gram1787_run : box27686_28_gram1786_left.bind (run row27686Orientation.signs 42 0x70627681608186b996b8967586756175978381738073975387a185a15371954185418621762121a0984061a5a6759183908382738173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0) = box27686_28_gram1787_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x70627681608186b996b8967586756175978381738073975387a185a15371954185418621762121a0984061a5a6759183908382738173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0 box27686_28_gram1787_run0_eq (box27686_28_gram1787_run32_eq)

def box27686_28_gram1787 : Tree 12 := .close 42 0x70627681608186b996b8967586756175978381738073975387a185a15371954185418621762121a0984061a5a6759183908382738173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0
private theorem box27686_28_gram1787_checked : box27686_28_gram1787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1786_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1787_run (by decide +kernel)

private def box27686_28_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1786_right.bind (run row27686Orientation.signs 32 0x862186b996b896758675617595718621762182a021a098409783827380739753765391439043615287a185a152a15371a271527195418541403184a021a0849043a7a073807375a154a1a471a371a27121a0))).map Grid.toRows)
private def box27686_28_gram1788_run0 : Option (Grid 12) := box27686_28_gram1788_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1788_run0_eq : (box27686_28_gram1786_right.bind (run row27686Orientation.signs 32 0x862186b996b896758675617595718621762182a021a098409783827380739753765391439043615287a185a152a15371a271527195418541403184a021a0849043a7a073807375a154a1a471a371a27121a0)) = box27686_28_gram1788_run0 := by decide +kernel

private def box27686_28_gram1788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1788_run0.bind (run row27686Orientation.signs 9 0x862186b996b8967586756175957186217621))).map Grid.toRows)
private def box27686_28_gram1788_run32 : Option (Grid 12) := box27686_28_gram1788_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1788_run32_eq : (box27686_28_gram1788_run0.bind (run row27686Orientation.signs 9 0x862186b996b8967586756175957186217621)) = box27686_28_gram1788_run32 := by decide +kernel

private theorem box27686_28_gram1788_run : box27686_28_gram1786_right.bind (run row27686Orientation.signs 41 0x862186b996b896758675617595718621762182a021a098409783827380739753765391439043615287a185a152a15371a271527195418541403184a021a0849043a7a073807375a154a1a471a371a27121a0) = box27686_28_gram1788_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x862186b996b896758675617595718621762182a021a098409783827380739753765391439043615287a185a152a15371a271527195418541403184a021a0849043a7a073807375a154a1a471a371a27121a0 box27686_28_gram1788_run0_eq (box27686_28_gram1788_run32_eq)

def box27686_28_gram1788 : Tree 12 := .close 41 0x862186b996b896758675617595718621762182a021a098409783827380739753765391439043615287a185a152a15371a271527195418541403184a021a0849043a7a073807375a154a1a471a371a27121a0
private theorem box27686_28_gram1788_checked : box27686_28_gram1788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1786_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1788_run (by decide +kernel)

def box27686_28_gram1786 : Tree 12 := .split 27 0x9840917381737653637287a1a081a27184a084908173807387a12130403184a0327043a7a07380736072a37153714371327187317031 1 10 (90779292159760) box27686_28_gram1787 box27686_28_gram1788
private theorem box27686_28_gram1786_checked : box27686_28_gram1786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1780_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1786_run box27686_28_gram1786_left_eq box27686_28_gram1786_right_eq box27686_28_gram1787_checked box27686_28_gram1788_checked

def box27686_28_gram1780 : Tree 12 := .split 3 0x75a1a4713271 3 7 (109169274574467) box27686_28_gram1781 box27686_28_gram1786
theorem box27686_28_gram1780_checked : box27686_28_gram1780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1779_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1780_run box27686_28_gram1780_left_eq box27686_28_gram1780_right_eq box27686_28_gram1781_checked box27686_28_gram1786_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
