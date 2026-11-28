module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1641_right.bind (run row27686Orientation.signs 2 0x61a575a1))).map Grid.toRows)
private def box27686_20_gram1669_run0 : Option (Grid 12) := box27686_20_gram1669_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1669_run0_eq : (box27686_20_gram1641_right.bind (run row27686Orientation.signs 2 0x61a575a1)) = box27686_20_gram1669_run0 := by decide +kernel

private theorem box27686_20_gram1669_run : box27686_20_gram1641_right.bind (run row27686Orientation.signs 2 0x61a575a1) = box27686_20_gram1669_run0 :=
  box27686_20_gram1669_run0_eq

private def box27686_20_gram1669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1669_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
private def box27686_20_gram1669_left : Option (Grid 12) := box27686_20_gram1669_leftRows.map Grid.ofRows
private theorem box27686_20_gram1669_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1669_run0 0 0 3 7 (100747079824984) false = box27686_20_gram1669_left := by decide +kernel

private def box27686_20_gram1669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1669_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
private def box27686_20_gram1669_right : Option (Grid 12) := box27686_20_gram1669_rightRows.map Grid.ofRows
private theorem box27686_20_gram1669_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1669_run0 0 0 3 7 (100747079824984) true = box27686_20_gram1669_right := by decide +kernel

private def box27686_20_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1669_left.bind (run row27686Orientation.signs 3 0xa273a3713270))).map Grid.toRows)
private def box27686_20_gram1670_run0 : Option (Grid 12) := box27686_20_gram1670_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1670_run0_eq : (box27686_20_gram1669_left.bind (run row27686Orientation.signs 3 0xa273a3713270)) = box27686_20_gram1670_run0 := by decide +kernel

private theorem box27686_20_gram1670_run : box27686_20_gram1669_left.bind (run row27686Orientation.signs 3 0xa273a3713270) = box27686_20_gram1670_run0 :=
  box27686_20_gram1670_run0_eq

private def box27686_20_gram1670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1670_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1670_left : Option (Grid 12) := box27686_20_gram1670_leftRows.map Grid.ofRows
private theorem box27686_20_gram1670_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1670_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1670_left := by decide +kernel

private def box27686_20_gram1670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1670_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1670_right : Option (Grid 12) := box27686_20_gram1670_rightRows.map Grid.ofRows
private theorem box27686_20_gram1670_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1670_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1670_right := by decide +kernel

private def box27686_20_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1670_left.bind (run row27686Orientation.signs 20 0x632060212130327060725371705195415431403132a7a0738073507375a1a3714371973175317031))).map Grid.toRows)
private def box27686_20_gram1671_run0 : Option (Grid 12) := box27686_20_gram1671_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1671_run0_eq : (box27686_20_gram1670_left.bind (run row27686Orientation.signs 20 0x632060212130327060725371705195415431403132a7a0738073507375a1a3714371973175317031)) = box27686_20_gram1671_run0 := by decide +kernel

private theorem box27686_20_gram1671_run : box27686_20_gram1670_left.bind (run row27686Orientation.signs 20 0x632060212130327060725371705195415431403132a7a0738073507375a1a3714371973175317031) = box27686_20_gram1671_run0 :=
  box27686_20_gram1671_run0_eq

private def box27686_20_gram1671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1671_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1671_left : Option (Grid 12) := box27686_20_gram1671_leftRows.map Grid.ofRows
private theorem box27686_20_gram1671_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1671_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1671_left := by decide +kernel

private def box27686_20_gram1671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1671_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1671_right : Option (Grid 12) := box27686_20_gram1671_rightRows.map Grid.ofRows
private theorem box27686_20_gram1671_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1671_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1671_right := by decide +kernel

private def box27686_20_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1671_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a0974086b998b661a59675819395439143a671a27140318621762198a0a940213086b943a782a732a79675617587a381938273954391439571a3514351a05150317621327098409740213061a57653914363525471537170514031a62184a032a084a743a787a3527375a1a471a371a271a051))).map Grid.toRows)
private def box27686_20_gram1672_run0 : Option (Grid 12) := box27686_20_gram1672_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1672_run0_eq : (box27686_20_gram1671_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a0974086b998b661a59675819395439143a671a27140318621762198a0a940213086b943a782a732a79675617587a381938273954391439571a3514351a05150317621327098409740213061a57653914363525471537170514031a62184a032a084a743a787a3527375a1a471a371a271a051)) = box27686_20_gram1672_run0 := by decide +kernel

private def box27686_20_gram1672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1672_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a0974086b998b661a59675819395439143a671a27140318621762198a0a940213086b943a782a732a79675617587a381938273))).map Grid.toRows)
private def box27686_20_gram1672_run32 : Option (Grid 12) := box27686_20_gram1672_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1672_run32_eq : (box27686_20_gram1672_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a0974086b998b661a59675819395439143a671a27140318621762198a0a940213086b943a782a732a79675617587a381938273)) = box27686_20_gram1672_run32 := by decide +kernel

private def box27686_20_gram1672_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1672_run32.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_20_gram1672_run64 : Option (Grid 12) := box27686_20_gram1672_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1672_run64_eq : (box27686_20_gram1672_run32.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_20_gram1672_run64 := by decide +kernel

private theorem box27686_20_gram1672_run : box27686_20_gram1671_left.bind (run row27686Orientation.signs 66 0x63b996b8b39898b6637596718621762182a0974086b998b661a59675819395439143a671a27140318621762198a0a940213086b943a782a732a79675617587a381938273954391439571a3514351a05150317621327098409740213061a57653914363525471537170514031a62184a032a084a743a787a3527375a1a471a371a271a051) = box27686_20_gram1672_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b996b8b39898b6637596718621762182a0974086b998b661a59675819395439143a671a27140318621762198a0a940213086b943a782a732a79675617587a381938273954391439571a3514351a05150317621327098409740213061a57653914363525471537170514031a62184a032a084a743a787a3527375a1a471a371a271a051 box27686_20_gram1672_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b6637596718621762182a0974086b998b661a59675819395439143a671a27140318621762198a0a940213086b943a782a732a79675617587a381938273 box27686_20_gram1672_run32_eq (box27686_20_gram1672_run64_eq))

def box27686_20_gram1672 : Tree 12 := .close 66 0x63b996b8b39898b6637596718621762182a0974086b998b661a59675819395439143a671a27140318621762198a0a940213086b943a782a732a79675617587a381938273954391439571a3514351a05150317621327098409740213061a57653914363525471537170514031a62184a032a084a743a787a3527375a1a471a371a271a051
private theorem box27686_20_gram1672_checked : box27686_20_gram1672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1671_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1672_run (by decide +kernel)

private def box27686_20_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1671_right.bind (run row27686Orientation.signs 15 0x321021a7a273a372a27121303210217442714231213042a732a7a451a351))).map Grid.toRows)
private def box27686_20_gram1673_run0 : Option (Grid 12) := box27686_20_gram1673_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1673_run0_eq : (box27686_20_gram1671_right.bind (run row27686Orientation.signs 15 0x321021a7a273a372a27121303210217442714231213042a732a7a451a351)) = box27686_20_gram1673_run0 := by decide +kernel

private theorem box27686_20_gram1673_run : box27686_20_gram1671_right.bind (run row27686Orientation.signs 15 0x321021a7a273a372a27121303210217442714231213042a732a7a451a351) = box27686_20_gram1673_run0 :=
  box27686_20_gram1673_run0_eq

def box27686_20_gram1673 : Tree 12 := .close 15 0x321021a7a273a372a27121303210217442714231213042a732a7a451a351
private theorem box27686_20_gram1673_checked : box27686_20_gram1673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1671_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1673_run (by decide +kernel)

def box27686_20_gram1671 : Tree 12 := .split 20 0x632060212130327060725371705195415431403132a7a0738073507375a1a3714371973175317031 1 10 (150397822255976) box27686_20_gram1672 box27686_20_gram1673
private theorem box27686_20_gram1671_checked : box27686_20_gram1671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1670_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1671_run box27686_20_gram1671_left_eq box27686_20_gram1671_right_eq box27686_20_gram1672_checked box27686_20_gram1673_checked

private def box27686_20_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1670_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a62161a5a62161a5a6212130a273a3723271213061525271327121306320a2735273a3723271213021a7a273a3725371a2713270213032a7914375a1a37143717031))).map Grid.toRows)
private def box27686_20_gram1674_run0 : Option (Grid 12) := box27686_20_gram1674_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1674_run0_eq : (box27686_20_gram1670_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a62161a5a62161a5a6212130a273a3723271213061525271327121306320a2735273a3723271213021a7a273a3725371a2713270213032a7914375a1a37143717031)) = box27686_20_gram1674_run0 := by decide +kernel

private def box27686_20_gram1674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1674_run0.bind (run row27686Orientation.signs 5 0x61a5a671762161a5a621))).map Grid.toRows)
private def box27686_20_gram1674_run32 : Option (Grid 12) := box27686_20_gram1674_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1674_run32_eq : (box27686_20_gram1674_run0.bind (run row27686Orientation.signs 5 0x61a5a671762161a5a621)) = box27686_20_gram1674_run32 := by decide +kernel

private theorem box27686_20_gram1674_run : box27686_20_gram1670_right.bind (run row27686Orientation.signs 37 0x61a5a671762161a5a62161a5a62161a5a6212130a273a3723271213061525271327121306320a2735273a3723271213021a7a273a3725371a2713270213032a7914375a1a37143717031) = box27686_20_gram1674_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a671762161a5a62161a5a62161a5a6212130a273a3723271213061525271327121306320a2735273a3723271213021a7a273a3725371a2713270213032a7914375a1a37143717031 box27686_20_gram1674_run0_eq (box27686_20_gram1674_run32_eq)

private def box27686_20_gram1674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1674_run32 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1674_left : Option (Grid 12) := box27686_20_gram1674_leftRows.map Grid.ofRows
private theorem box27686_20_gram1674_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1674_run32 0 0 1 10 (150397822255976) false = box27686_20_gram1674_left := by decide +kernel

private def box27686_20_gram1674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1674_run32 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1674_right : Option (Grid 12) := box27686_20_gram1674_rightRows.map Grid.ofRows
private theorem box27686_20_gram1674_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1674_run32 0 0 1 10 (150397822255976) true = box27686_20_gram1674_right := by decide +kernel

private def box27686_20_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1674_left.bind (run row27686Orientation.signs 32 0x409884a798b687a386a380a38673a073a3727032a671a271876196314031a6217621a321632198402130321084a743a721a761a587a380a3a073a372a0727032a671a271876176212130321021a761a5a671a471a2717621))).map Grid.toRows)
private def box27686_20_gram1675_run0 : Option (Grid 12) := box27686_20_gram1675_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1675_run0_eq : (box27686_20_gram1674_left.bind (run row27686Orientation.signs 32 0x409884a798b687a386a380a38673a073a3727032a671a271876196314031a6217621a321632198402130321084a743a721a761a587a380a3a073a372a0727032a671a271876176212130321021a761a5a671a471a2717621)) = box27686_20_gram1675_run0 := by decide +kernel

private def box27686_20_gram1675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1675_run0.bind (run row27686Orientation.signs 12 0x409884a798b687a386a380a38673a073a3727032a671a271))).map Grid.toRows)
private def box27686_20_gram1675_run32 : Option (Grid 12) := box27686_20_gram1675_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1675_run32_eq : (box27686_20_gram1675_run0.bind (run row27686Orientation.signs 12 0x409884a798b687a386a380a38673a073a3727032a671a271)) = box27686_20_gram1675_run32 := by decide +kernel

private theorem box27686_20_gram1675_run : box27686_20_gram1674_left.bind (run row27686Orientation.signs 44 0x409884a798b687a386a380a38673a073a3727032a671a271876196314031a6217621a321632198402130321084a743a721a761a587a380a3a073a372a0727032a671a271876176212130321021a761a5a671a471a2717621) = box27686_20_gram1675_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409884a798b687a386a380a38673a073a3727032a671a271876196314031a6217621a321632198402130321084a743a721a761a587a380a3a073a372a0727032a671a271876176212130321021a761a5a671a471a2717621 box27686_20_gram1675_run0_eq (box27686_20_gram1675_run32_eq)

def box27686_20_gram1675 : Tree 12 := .close 44 0x409884a798b687a386a380a38673a073a3727032a671a271876196314031a6217621a321632198402130321084a743a721a761a587a380a3a073a372a0727032a671a271876176212130321021a761a5a671a471a2717621
private theorem box27686_20_gram1675_checked : box27686_20_gram1675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1674_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1675_run (by decide +kernel)

private def box27686_20_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1674_right.bind (run row27686Orientation.signs 5 0x321032a721a7a273a371))).map Grid.toRows)
private def box27686_20_gram1676_run0 : Option (Grid 12) := box27686_20_gram1676_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1676_run0_eq : (box27686_20_gram1674_right.bind (run row27686Orientation.signs 5 0x321032a721a7a273a371)) = box27686_20_gram1676_run0 := by decide +kernel

private theorem box27686_20_gram1676_run : box27686_20_gram1674_right.bind (run row27686Orientation.signs 5 0x321032a721a7a273a371) = box27686_20_gram1676_run0 :=
  box27686_20_gram1676_run0_eq

def box27686_20_gram1676 : Tree 12 := .close 5 0x321032a721a7a273a371
private theorem box27686_20_gram1676_checked : box27686_20_gram1676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1674_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1676_run (by decide +kernel)

def box27686_20_gram1674 : Tree 12 := .split 37 0x61a5a671762161a5a62161a5a62161a5a6212130a273a3723271213061525271327121306320a2735273a3723271213021a7a273a3725371a2713270213032a7914375a1a37143717031 1 10 (150397822255976) box27686_20_gram1675 box27686_20_gram1676
private theorem box27686_20_gram1674_checked : box27686_20_gram1674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1670_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1674_run box27686_20_gram1674_left_eq box27686_20_gram1674_right_eq box27686_20_gram1675_checked box27686_20_gram1676_checked

def box27686_20_gram1670 : Tree 12 := .split 3 0xa273a3713270 1 7 (-58767201607449) box27686_20_gram1671 box27686_20_gram1674
private theorem box27686_20_gram1670_checked : box27686_20_gram1670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1669_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1670_run box27686_20_gram1670_left_eq box27686_20_gram1670_right_eq box27686_20_gram1671_checked box27686_20_gram1674_checked

private def box27686_20_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1669_right.bind (run row27686Orientation.signs 13 0x21303210213032102130321032a7a351213032a7a273a3715371))).map Grid.toRows)
private def box27686_20_gram1677_run0 : Option (Grid 12) := box27686_20_gram1677_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1677_run0_eq : (box27686_20_gram1669_right.bind (run row27686Orientation.signs 13 0x21303210213032102130321032a7a351213032a7a273a3715371)) = box27686_20_gram1677_run0 := by decide +kernel

private theorem box27686_20_gram1677_run : box27686_20_gram1669_right.bind (run row27686Orientation.signs 13 0x21303210213032102130321032a7a351213032a7a273a3715371) = box27686_20_gram1677_run0 :=
  box27686_20_gram1677_run0_eq

private def box27686_20_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1677_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1677_left : Option (Grid 12) := box27686_20_gram1677_leftRows.map Grid.ofRows
private theorem box27686_20_gram1677_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1677_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1677_left := by decide +kernel

private def box27686_20_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1677_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1677_right : Option (Grid 12) := box27686_20_gram1677_rightRows.map Grid.ofRows
private theorem box27686_20_gram1677_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1677_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1677_right := by decide +kernel

private def box27686_20_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1677_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_20_gram1678_run0 : Option (Grid 12) := box27686_20_gram1678_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1678_run0_eq : (box27686_20_gram1677_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_20_gram1678_run0 := by decide +kernel

private theorem box27686_20_gram1678_run : box27686_20_gram1677_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_20_gram1678_run0 :=
  box27686_20_gram1678_run0_eq

def box27686_20_gram1678 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_20_gram1678_checked : box27686_20_gram1678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1677_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1678_run (by decide +kernel)

private def box27686_20_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1677_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_20_gram1679_run0 : Option (Grid 12) := box27686_20_gram1679_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1679_run0_eq : (box27686_20_gram1677_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a2712130321032a721a7a371a271)) = box27686_20_gram1679_run0 := by decide +kernel

private theorem box27686_20_gram1679_run : box27686_20_gram1677_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a2712130321032a721a7a371a271) = box27686_20_gram1679_run0 :=
  box27686_20_gram1679_run0_eq

def box27686_20_gram1679 : Tree 12 := .close 13 0x21a7a273a3722130321021a7a2712130321032a721a7a371a271
private theorem box27686_20_gram1679_checked : box27686_20_gram1679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1677_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1679_run (by decide +kernel)

def box27686_20_gram1677 : Tree 12 := .split 13 0x21303210213032102130321032a7a351213032a7a273a3715371 1 7 (-58767201607449) box27686_20_gram1678 box27686_20_gram1679
private theorem box27686_20_gram1677_checked : box27686_20_gram1677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1669_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1677_run box27686_20_gram1677_left_eq box27686_20_gram1677_right_eq box27686_20_gram1678_checked box27686_20_gram1679_checked

def box27686_20_gram1669 : Tree 12 := .split 2 0x61a575a1 3 7 (100747079824984) box27686_20_gram1670 box27686_20_gram1677
theorem box27686_20_gram1669_checked : box27686_20_gram1669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1641_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1669_run box27686_20_gram1669_left_eq box27686_20_gram1669_right_eq box27686_20_gram1670_checked box27686_20_gram1677_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
