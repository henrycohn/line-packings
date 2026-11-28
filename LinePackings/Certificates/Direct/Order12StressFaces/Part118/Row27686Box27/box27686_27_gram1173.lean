module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1163_right.bind (run row27686Orientation.signs 10 0x21733210217321303210217332102130321075a1))).map Grid.toRows)
private def box27686_27_gram1173_run0 : Option (Grid 12) := box27686_27_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1173_run0_eq : (box27686_27_gram1163_right.bind (run row27686Orientation.signs 10 0x21733210217321303210217332102130321075a1)) = box27686_27_gram1173_run0 := by decide +kernel

private theorem box27686_27_gram1173_run : box27686_27_gram1163_right.bind (run row27686Orientation.signs 10 0x21733210217321303210217332102130321075a1) = box27686_27_gram1173_run0 :=
  box27686_27_gram1173_run0_eq

private def box27686_27_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1173_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
private def box27686_27_gram1173_left : Option (Grid 12) := box27686_27_gram1173_leftRows.map Grid.ofRows
private theorem box27686_27_gram1173_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1173_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1173_left := by decide +kernel

private def box27686_27_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1173_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
private def box27686_27_gram1173_right : Option (Grid 12) := box27686_27_gram1173_rightRows.map Grid.ofRows
private theorem box27686_27_gram1173_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1173_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1173_right := by decide +kernel

private def box27686_27_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1173_left.bind (run row27686Orientation.signs 31 0x2130321081732173703287a1213032108173217387a12130321085738173217387a1213032108173217387a12130321081732173637287a1537121303210))).map Grid.toRows)
private def box27686_27_gram1174_run0 : Option (Grid 12) := box27686_27_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1174_run0_eq : (box27686_27_gram1173_left.bind (run row27686Orientation.signs 31 0x2130321081732173703287a1213032108173217387a12130321085738173217387a1213032108173217387a12130321081732173637287a1537121303210)) = box27686_27_gram1174_run0 := by decide +kernel

private theorem box27686_27_gram1174_run : box27686_27_gram1173_left.bind (run row27686Orientation.signs 31 0x2130321081732173703287a1213032108173217387a12130321085738173217387a1213032108173217387a12130321081732173637287a1537121303210) = box27686_27_gram1174_run0 :=
  box27686_27_gram1174_run0_eq

private def box27686_27_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1174_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
private def box27686_27_gram1174_left : Option (Grid 12) := box27686_27_gram1174_leftRows.map Grid.ofRows
private theorem box27686_27_gram1174_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1174_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1174_left := by decide +kernel

private def box27686_27_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1174_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
private def box27686_27_gram1174_right : Option (Grid 12) := box27686_27_gram1174_rightRows.map Grid.ofRows
private theorem box27686_27_gram1174_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1174_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1174_right := by decide +kernel

private def box27686_27_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1174_left.bind (run row27686Orientation.signs 32 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387b276b165b783b183827381737632b781862191806387b58661a5b165763287a1a62186216387b58661a5a685b7949783b1838273817387a185a1a62186217621984063a884a761a5a6858273817380736352615287a185a18471a621862161a5a685827352738173615287a185a15371a27352738173765387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram1175_run0 : Option (Grid 12) := box27686_27_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1175_run0_eq : (box27686_27_gram1174_left.bind (run row27686Orientation.signs 32 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387b276b165b783b183827381737632b781862191806387b58661a5b165763287a1a62186216387b58661a5a685b7949783b1838273817387a185a1a62186217621984063a884a761a5a6858273817380736352615287a185a18471a621862161a5a685827352738173615287a185a15371a27352738173765387a175a1a471a371)) = box27686_27_gram1175_run0 := by decide +kernel

private def box27686_27_gram1175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1175_run0.bind (run row27686Orientation.signs 32 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387b276b165b783b183827381737632b781862191806387b58661a5b165763287a1a62186216387b58661a5a685b7949783b1838273817387a185a1a62186217621))).map Grid.toRows)
private def box27686_27_gram1175_run32 : Option (Grid 12) := box27686_27_gram1175_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1175_run32_eq : (box27686_27_gram1175_run0.bind (run row27686Orientation.signs 32 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387b276b165b783b183827381737632b781862191806387b58661a5b165763287a1a62186216387b58661a5a685b7949783b1838273817387a185a1a62186217621)) = box27686_27_gram1175_run32 := by decide +kernel

private def box27686_27_gram1175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1175_run32.bind (run row27686Orientation.signs 32 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387))).map Grid.toRows)
private def box27686_27_gram1175_run64 : Option (Grid 12) := box27686_27_gram1175_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1175_run64_eq : (box27686_27_gram1175_run32.bind (run row27686Orientation.signs 32 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387)) = box27686_27_gram1175_run64 := by decide +kernel

private theorem box27686_27_gram1175_run : box27686_27_gram1174_left.bind (run row27686Orientation.signs 96 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387b276b165b783b183827381737632b781862191806387b58661a5b165763287a1a62186216387b58661a5a685b7949783b1838273817387a185a1a62186217621984063a884a761a5a6858273817380736352615287a185a18471a621862161a5a685827352738173615287a185a15371a27352738173765387a175a1a471a371) = box27686_27_gram1175_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387b276b165b783b183827381737632b781862191806387b58661a5b165763287a1a62186216387b58661a5a685b7949783b1838273817387a185a1a62186217621984063a884a761a5a6858273817380736352615287a185a18471a621862161a5a685827352738173615287a185a15371a27352738173765387a175a1a471a371 box27686_27_gram1175_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387b276b165b783b183827381737632b781862191806387b58661a5b165763287a1a62186216387b58661a5a685b7949783b1838273817387a185a1a62186217621 box27686_27_gram1175_run32_eq (box27686_27_gram1175_run64_eq))

def box27686_27_gram1175 : Tree 12 := .close 96 0x81b6b186817686a561a5a675b193617375637653b36276326371537191b863878576b1766175b193b783b283617375637653b3627632b2816387b37676326387b276b165b783b183827381737632b781862191806387b58661a5b165763287a1a62186216387b58661a5a685b7949783b1838273817387a185a1a62186217621984063a884a761a5a6858273817380736352615287a185a18471a621862161a5a685827352738173615287a185a15371a27352738173765387a175a1a471a371
private theorem box27686_27_gram1175_checked : box27686_27_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1174_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1175_run (by decide +kernel)

private def box27686_27_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1174_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62184a761a5a685b165817387a185a1a6219180b58661a5a685a6218621817380737653615287a185a1a27382735273817387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram1176_run0 : Option (Grid 12) := box27686_27_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1176_run0_eq : (box27686_27_gram1174_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62184a761a5a685b165817387a185a1a6219180b58661a5a685a6218621817380737653615287a185a1a27382735273817387a175a1a471a371)) = box27686_27_gram1176_run0 := by decide +kernel

private theorem box27686_27_gram1176_run : box27686_27_gram1174_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62184a761a5a685b165817387a185a1a6219180b58661a5a685a6218621817380737653615287a185a1a27382735273817387a175a1a471a371) = box27686_27_gram1176_run0 :=
  box27686_27_gram1176_run0_eq

private def box27686_27_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1176_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1176_left : Option (Grid 12) := box27686_27_gram1176_leftRows.map Grid.ofRows
private theorem box27686_27_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1176_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1176_left := by decide +kernel

private def box27686_27_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1176_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1176_right : Option (Grid 12) := box27686_27_gram1176_rightRows.map Grid.ofRows
private theorem box27686_27_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1176_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1176_right := by decide +kernel

private def box27686_27_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1176_left.bind (run row27686Orientation.signs 32 0x856282618541862186b961a996b896a561a5a9749674957491748493a983978397539843954387a18471547153714371a62186217621984043a764a59574a27382735273817387a175a184a154a1a471a3719731))).map Grid.toRows)
private def box27686_27_gram1177_run0 : Option (Grid 12) := box27686_27_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1177_run0_eq : (box27686_27_gram1176_left.bind (run row27686Orientation.signs 32 0x856282618541862186b961a996b896a561a5a9749674957491748493a983978397539843954387a18471547153714371a62186217621984043a764a59574a27382735273817387a175a184a154a1a471a3719731)) = box27686_27_gram1177_run0 := by decide +kernel

private def box27686_27_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1177_run0.bind (run row27686Orientation.signs 10 0x856282618541862186b961a996b896a561a5a974))).map Grid.toRows)
private def box27686_27_gram1177_run32 : Option (Grid 12) := box27686_27_gram1177_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1177_run32_eq : (box27686_27_gram1177_run0.bind (run row27686Orientation.signs 10 0x856282618541862186b961a996b896a561a5a974)) = box27686_27_gram1177_run32 := by decide +kernel

private theorem box27686_27_gram1177_run : box27686_27_gram1176_left.bind (run row27686Orientation.signs 42 0x856282618541862186b961a996b896a561a5a9749674957491748493a983978397539843954387a18471547153714371a62186217621984043a764a59574a27382735273817387a175a184a154a1a471a3719731) = box27686_27_gram1177_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x856282618541862186b961a996b896a561a5a9749674957491748493a983978397539843954387a18471547153714371a62186217621984043a764a59574a27382735273817387a175a184a154a1a471a3719731 box27686_27_gram1177_run0_eq (box27686_27_gram1177_run32_eq)

def box27686_27_gram1177 : Tree 12 := .close 42 0x856282618541862186b961a996b896a561a5a9749674957491748493a983978397539843954387a18471547153714371a62186217621984043a764a59574a27382735273817387a175a184a154a1a471a3719731
private theorem box27686_27_gram1177_checked : box27686_27_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1176_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1177_run (by decide +kernel)

private def box27686_27_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1176_right.bind (run row27686Orientation.signs 32 0x1053536250212130321063b8b3a6ba8652732173b3526352a681b2815371a6218621632121303210b58661a5a6856175b1838573a273827352738173217387a175a18671a37153717621))).map Grid.toRows)
private def box27686_27_gram1178_run0 : Option (Grid 12) := box27686_27_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1178_run0_eq : (box27686_27_gram1176_right.bind (run row27686Orientation.signs 32 0x1053536250212130321063b8b3a6ba8652732173b3526352a681b2815371a6218621632121303210b58661a5a6856175b1838573a273827352738173217387a175a18671a37153717621)) = box27686_27_gram1178_run0 := by decide +kernel

private def box27686_27_gram1178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1178_run0.bind (run row27686Orientation.signs 5 0x10535362502121303210))).map Grid.toRows)
private def box27686_27_gram1178_run32 : Option (Grid 12) := box27686_27_gram1178_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1178_run32_eq : (box27686_27_gram1178_run0.bind (run row27686Orientation.signs 5 0x10535362502121303210)) = box27686_27_gram1178_run32 := by decide +kernel

private theorem box27686_27_gram1178_run : box27686_27_gram1176_right.bind (run row27686Orientation.signs 37 0x1053536250212130321063b8b3a6ba8652732173b3526352a681b2815371a6218621632121303210b58661a5a6856175b1838573a273827352738173217387a175a18671a37153717621) = box27686_27_gram1178_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x1053536250212130321063b8b3a6ba8652732173b3526352a681b2815371a6218621632121303210b58661a5a6856175b1838573a273827352738173217387a175a18671a37153717621 box27686_27_gram1178_run0_eq (box27686_27_gram1178_run32_eq)

def box27686_27_gram1178 : Tree 12 := .close 37 0x1053536250212130321063b8b3a6ba8652732173b3526352a681b2815371a6218621632121303210b58661a5a6856175b1838573a273827352738173217387a175a18671a37153717621
private theorem box27686_27_gram1178_checked : box27686_27_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1176_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1178_run (by decide +kernel)

def box27686_27_gram1176 : Tree 12 := .split 32 0x61a5a62161a5a62184a761a5a685b165817387a185a1a6219180b58661a5a685a6218621817380737653615287a185a1a27382735273817387a175a1a471a371 1 7 (-39416545444152) box27686_27_gram1177 box27686_27_gram1178
private theorem box27686_27_gram1176_checked : box27686_27_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1174_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1176_run box27686_27_gram1176_left_eq box27686_27_gram1176_right_eq box27686_27_gram1177_checked box27686_27_gram1178_checked

def box27686_27_gram1174 : Tree 12 := .split 31 0x2130321081732173703287a1213032108173217387a12130321085738173217387a1213032108173217387a12130321081732173637287a1537121303210 1 10 (84708178831131) box27686_27_gram1175 box27686_27_gram1176
private theorem box27686_27_gram1174_checked : box27686_27_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1173_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1174_run box27686_27_gram1174_left_eq box27686_27_gram1174_right_eq box27686_27_gram1175_checked box27686_27_gram1176_checked

private def box27686_27_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1173_right.bind (run row27686Orientation.signs 18 0x213032102173213032102173213032102173213032102130321021736372537121303210))).map Grid.toRows)
private def box27686_27_gram1179_run0 : Option (Grid 12) := box27686_27_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1179_run0_eq : (box27686_27_gram1173_right.bind (run row27686Orientation.signs 18 0x213032102173213032102173213032102173213032102130321021736372537121303210)) = box27686_27_gram1179_run0 := by decide +kernel

private theorem box27686_27_gram1179_run : box27686_27_gram1173_right.bind (run row27686Orientation.signs 18 0x213032102173213032102173213032102173213032102130321021736372537121303210) = box27686_27_gram1179_run0 :=
  box27686_27_gram1179_run0_eq

private def box27686_27_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1179_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
private def box27686_27_gram1179_left : Option (Grid 12) := box27686_27_gram1179_leftRows.map Grid.ofRows
private theorem box27686_27_gram1179_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1179_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1179_left := by decide +kernel

private def box27686_27_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1179_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
private def box27686_27_gram1179_right : Option (Grid 12) := box27686_27_gram1179_rightRows.map Grid.ofRows
private theorem box27686_27_gram1179_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1179_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1179_right := by decide +kernel

private def box27686_27_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1179_left.bind (run row27686Orientation.signs 14 0x862184a78273527381737653615287a153715273817387a175a1a471))).map Grid.toRows)
private def box27686_27_gram1180_run0 : Option (Grid 12) := box27686_27_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1180_run0_eq : (box27686_27_gram1179_left.bind (run row27686Orientation.signs 14 0x862184a78273527381737653615287a153715273817387a175a1a471)) = box27686_27_gram1180_run0 := by decide +kernel

private theorem box27686_27_gram1180_run : box27686_27_gram1179_left.bind (run row27686Orientation.signs 14 0x862184a78273527381737653615287a153715273817387a175a1a471) = box27686_27_gram1180_run0 :=
  box27686_27_gram1180_run0_eq

private def box27686_27_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1180_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1180_left : Option (Grid 12) := box27686_27_gram1180_leftRows.map Grid.ofRows
private theorem box27686_27_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1180_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1180_left := by decide +kernel

private def box27686_27_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1180_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1180_right : Option (Grid 12) := box27686_27_gram1180_rightRows.map Grid.ofRows
private theorem box27686_27_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1180_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1180_right := by decide +kernel

private def box27686_27_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1180_left.bind (run row27686Orientation.signs 32 0x856282618541862186b961a996b896a561a5a685a974957491748493a98397838573a6539843635287a184715471537143718621984043a761a58273527381738073a653635287a175a184a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1181_run0 : Option (Grid 12) := box27686_27_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1181_run0_eq : (box27686_27_gram1180_left.bind (run row27686Orientation.signs 32 0x856282618541862186b961a996b896a561a5a685a974957491748493a98397838573a6539843635287a184715471537143718621984043a761a58273527381738073a653635287a175a184a1a471a3717031)) = box27686_27_gram1181_run0 := by decide +kernel

private def box27686_27_gram1181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1181_run0.bind (run row27686Orientation.signs 9 0x856282618541862186b961a996b896a561a5))).map Grid.toRows)
private def box27686_27_gram1181_run32 : Option (Grid 12) := box27686_27_gram1181_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1181_run32_eq : (box27686_27_gram1181_run0.bind (run row27686Orientation.signs 9 0x856282618541862186b961a996b896a561a5)) = box27686_27_gram1181_run32 := by decide +kernel

private theorem box27686_27_gram1181_run : box27686_27_gram1180_left.bind (run row27686Orientation.signs 41 0x856282618541862186b961a996b896a561a5a685a974957491748493a98397838573a6539843635287a184715471537143718621984043a761a58273527381738073a653635287a175a184a1a471a3717031) = box27686_27_gram1181_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x856282618541862186b961a996b896a561a5a685a974957491748493a98397838573a6539843635287a184715471537143718621984043a761a58273527381738073a653635287a175a184a1a471a3717031 box27686_27_gram1181_run0_eq (box27686_27_gram1181_run32_eq)

def box27686_27_gram1181 : Tree 12 := .close 41 0x856282618541862186b961a996b896a561a5a685a974957491748493a98397838573a6539843635287a184715471537143718621984043a761a58273527381738073a653635287a175a184a1a471a3717031
private theorem box27686_27_gram1181_checked : box27686_27_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1180_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1181_run (by decide +kernel)

private def box27686_27_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1180_right.bind (run row27686Orientation.signs 32 0x856285a182616187528685766175867385738273527363527632321063878173217387a15371862176212130321063a861a5a6858573527381732173a653635287a175a1a3715371))).map Grid.toRows)
private def box27686_27_gram1182_run0 : Option (Grid 12) := box27686_27_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1182_run0_eq : (box27686_27_gram1180_right.bind (run row27686Orientation.signs 32 0x856285a182616187528685766175867385738273527363527632321063878173217387a15371862176212130321063a861a5a6858573527381732173a653635287a175a1a3715371)) = box27686_27_gram1182_run0 := by decide +kernel

private def box27686_27_gram1182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1182_run0.bind (run row27686Orientation.signs 4 0x856285a182616187))).map Grid.toRows)
private def box27686_27_gram1182_run32 : Option (Grid 12) := box27686_27_gram1182_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1182_run32_eq : (box27686_27_gram1182_run0.bind (run row27686Orientation.signs 4 0x856285a182616187)) = box27686_27_gram1182_run32 := by decide +kernel

private theorem box27686_27_gram1182_run : box27686_27_gram1180_right.bind (run row27686Orientation.signs 36 0x856285a182616187528685766175867385738273527363527632321063878173217387a15371862176212130321063a861a5a6858573527381732173a653635287a175a1a3715371) = box27686_27_gram1182_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x856285a182616187528685766175867385738273527363527632321063878173217387a15371862176212130321063a861a5a6858573527381732173a653635287a175a1a3715371 box27686_27_gram1182_run0_eq (box27686_27_gram1182_run32_eq)

def box27686_27_gram1182 : Tree 12 := .close 36 0x856285a182616187528685766175867385738273527363527632321063878173217387a15371862176212130321063a861a5a6858573527381732173a653635287a175a1a3715371
private theorem box27686_27_gram1182_checked : box27686_27_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1180_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1182_run (by decide +kernel)

def box27686_27_gram1180 : Tree 12 := .split 14 0x862184a78273527381737653615287a153715273817387a175a1a471 1 7 (-39416545444152) box27686_27_gram1181 box27686_27_gram1182
private theorem box27686_27_gram1180_checked : box27686_27_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1179_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1180_run box27686_27_gram1180_left_eq box27686_27_gram1180_right_eq box27686_27_gram1181_checked box27686_27_gram1182_checked

private def box27686_27_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1179_right.bind (run row27686Orientation.signs 23 0x817387a185a1817387a184a761a58173a653635287a1527381737653635287a153715273817387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram1183_run0 : Option (Grid 12) := box27686_27_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1183_run0_eq : (box27686_27_gram1179_right.bind (run row27686Orientation.signs 23 0x817387a185a1817387a184a761a58173a653635287a1527381737653635287a153715273817387a175a1a471a371)) = box27686_27_gram1183_run0 := by decide +kernel

private theorem box27686_27_gram1183_run : box27686_27_gram1179_right.bind (run row27686Orientation.signs 23 0x817387a185a1817387a184a761a58173a653635287a1527381737653635287a153715273817387a175a1a471a371) = box27686_27_gram1183_run0 :=
  box27686_27_gram1183_run0_eq

private def box27686_27_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1183_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1183_left : Option (Grid 12) := box27686_27_gram1183_leftRows.map Grid.ofRows
private theorem box27686_27_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1183_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1183_left := by decide +kernel

private def box27686_27_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1183_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1183_right : Option (Grid 12) := box27686_27_gram1183_rightRows.map Grid.ofRows
private theorem box27686_27_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1183_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1183_right := by decide +kernel

private def box27686_27_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1183_left.bind (run row27686Orientation.signs 32 0x409898b68073967184719731403186217621984096b861a5917484939783a653635287a15371437140318621984043a761a58273527381738073a653635287a175a184a1a4718471a371537140717031))).map Grid.toRows)
private def box27686_27_gram1184_run0 : Option (Grid 12) := box27686_27_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1184_run0_eq : (box27686_27_gram1183_left.bind (run row27686Orientation.signs 32 0x409898b68073967184719731403186217621984096b861a5917484939783a653635287a15371437140318621984043a761a58273527381738073a653635287a175a184a1a4718471a371537140717031)) = box27686_27_gram1184_run0 := by decide +kernel

private def box27686_27_gram1184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1184_run0.bind (run row27686Orientation.signs 8 0x409898b6807396718471973140318621))).map Grid.toRows)
private def box27686_27_gram1184_run32 : Option (Grid 12) := box27686_27_gram1184_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1184_run32_eq : (box27686_27_gram1184_run0.bind (run row27686Orientation.signs 8 0x409898b6807396718471973140318621)) = box27686_27_gram1184_run32 := by decide +kernel

private theorem box27686_27_gram1184_run : box27686_27_gram1183_left.bind (run row27686Orientation.signs 40 0x409898b68073967184719731403186217621984096b861a5917484939783a653635287a15371437140318621984043a761a58273527381738073a653635287a175a184a1a4718471a371537140717031) = box27686_27_gram1184_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b68073967184719731403186217621984096b861a5917484939783a653635287a15371437140318621984043a761a58273527381738073a653635287a175a184a1a4718471a371537140717031 box27686_27_gram1184_run0_eq (box27686_27_gram1184_run32_eq)

def box27686_27_gram1184 : Tree 12 := .close 40 0x409898b68073967184719731403186217621984096b861a5917484939783a653635287a15371437140318621984043a761a58273527381738073a653635287a175a184a1a4718471a371537140717031
private theorem box27686_27_gram1184_checked : box27686_27_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1183_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1184_run (by decide +kernel)

private def box27686_27_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1183_right.bind (run row27686Orientation.signs 32 0x61a5a6756173756376326371321063b8b3a6ba866375617521737632a681a621862121303210638761a5a6856175a273827381732173635287a185a176212130321063a861a5a6856175857352738173217387a185a15371a621862176212130321061a5a68561758573a27382738173217387a175a1a37153717621))).map Grid.toRows)
private def box27686_27_gram1185_run0 : Option (Grid 12) := box27686_27_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1185_run0_eq : (box27686_27_gram1183_right.bind (run row27686Orientation.signs 32 0x61a5a6756173756376326371321063b8b3a6ba866375617521737632a681a621862121303210638761a5a6856175a273827381732173635287a185a176212130321063a861a5a6856175857352738173217387a185a15371a621862176212130321061a5a68561758573a27382738173217387a175a1a37153717621)) = box27686_27_gram1185_run0 := by decide +kernel

private def box27686_27_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1185_run0.bind (run row27686Orientation.signs 30 0x61a5a6756173756376326371321063b8b3a6ba866375617521737632a681a621862121303210638761a5a6856175a273827381732173635287a185a1))).map Grid.toRows)
private def box27686_27_gram1185_run32 : Option (Grid 12) := box27686_27_gram1185_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1185_run32_eq : (box27686_27_gram1185_run0.bind (run row27686Orientation.signs 30 0x61a5a6756173756376326371321063b8b3a6ba866375617521737632a681a621862121303210638761a5a6856175a273827381732173635287a185a1)) = box27686_27_gram1185_run32 := by decide +kernel

private theorem box27686_27_gram1185_run : box27686_27_gram1183_right.bind (run row27686Orientation.signs 62 0x61a5a6756173756376326371321063b8b3a6ba866375617521737632a681a621862121303210638761a5a6856175a273827381732173635287a185a176212130321063a861a5a6856175857352738173217387a185a15371a621862176212130321061a5a68561758573a27382738173217387a175a1a37153717621) = box27686_27_gram1185_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x61a5a6756173756376326371321063b8b3a6ba866375617521737632a681a621862121303210638761a5a6856175a273827381732173635287a185a176212130321063a861a5a6856175857352738173217387a185a15371a621862176212130321061a5a68561758573a27382738173217387a175a1a37153717621 box27686_27_gram1185_run0_eq (box27686_27_gram1185_run32_eq)

def box27686_27_gram1185 : Tree 12 := .close 62 0x61a5a6756173756376326371321063b8b3a6ba866375617521737632a681a621862121303210638761a5a6856175a273827381732173635287a185a176212130321063a861a5a6856175857352738173217387a185a15371a621862176212130321061a5a68561758573a27382738173217387a175a1a37153717621
private theorem box27686_27_gram1185_checked : box27686_27_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1183_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1185_run (by decide +kernel)

def box27686_27_gram1183 : Tree 12 := .split 23 0x817387a185a1817387a184a761a58173a653635287a1527381737653635287a153715273817387a175a1a471a371 1 7 (-39416545444152) box27686_27_gram1184 box27686_27_gram1185
private theorem box27686_27_gram1183_checked : box27686_27_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1179_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1183_run box27686_27_gram1183_left_eq box27686_27_gram1183_right_eq box27686_27_gram1184_checked box27686_27_gram1185_checked

def box27686_27_gram1179 : Tree 12 := .split 18 0x213032102173213032102173213032102173213032102130321021736372537121303210 1 10 (84708178831131) box27686_27_gram1180 box27686_27_gram1183
private theorem box27686_27_gram1179_checked : box27686_27_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1173_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1179_run box27686_27_gram1179_left_eq box27686_27_gram1179_right_eq box27686_27_gram1180_checked box27686_27_gram1183_checked

def box27686_27_gram1173 : Tree 12 := .split 10 0x21733210217321303210217332102130321075a1 3 7 (32307654408944) box27686_27_gram1174 box27686_27_gram1179
theorem box27686_27_gram1173_checked : box27686_27_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1163_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1173_run box27686_27_gram1173_left_eq box27686_27_gram1173_right_eq box27686_27_gram1174_checked box27686_27_gram1179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
