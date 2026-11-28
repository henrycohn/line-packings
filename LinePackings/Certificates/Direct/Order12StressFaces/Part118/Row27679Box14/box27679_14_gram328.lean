module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

/-! # Gram checks for row 27679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_14_gram328_run : box27679_14_gram327_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram327_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram327_left

private def box27679_14_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram327_left 0 0 3 4 (150085477613843) false).map Grid.toRows)
private def box27679_14_gram328_left : Option (Grid 12) := box27679_14_gram328_leftRows.map Grid.ofRows
private theorem box27679_14_gram328_left_eq : splitChild? row27679Orientation.signs box27679_14_gram327_left 0 0 3 4 (150085477613843) false = box27679_14_gram328_left := by decide +kernel

private def box27679_14_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram327_left 0 0 3 4 (150085477613843) true).map Grid.toRows)
private def box27679_14_gram328_right : Option (Grid 12) := box27679_14_gram328_rightRows.map Grid.ofRows
private theorem box27679_14_gram328_right_eq : splitChild? row27679Orientation.signs box27679_14_gram327_left 0 0 3 4 (150085477613843) true = box27679_14_gram328_right := by decide +kernel

private def box27679_14_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram328_left.bind (run row27679Orientation.signs 7 0xa897a39797419831a38791437341))).map Grid.toRows)
private def box27679_14_gram329_run0 : Option (Grid 12) := box27679_14_gram329_run0Rows.map Grid.ofRows
private theorem box27679_14_gram329_run0_eq : (box27679_14_gram328_left.bind (run row27679Orientation.signs 7 0xa897a39797419831a38791437341)) = box27679_14_gram329_run0 := by decide +kernel

private theorem box27679_14_gram329_run : box27679_14_gram328_left.bind (run row27679Orientation.signs 7 0xa897a39797419831a38791437341) = box27679_14_gram329_run0 :=
  box27679_14_gram329_run0_eq

private def box27679_14_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram329_run0 0 0 1 7 (-75293651056207) false).map Grid.toRows)
private def box27679_14_gram329_left : Option (Grid 12) := box27679_14_gram329_leftRows.map Grid.ofRows
private theorem box27679_14_gram329_left_eq : splitChild? row27679Orientation.signs box27679_14_gram329_run0 0 0 1 7 (-75293651056207) false = box27679_14_gram329_left := by decide +kernel

private def box27679_14_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram329_run0 0 0 1 7 (-75293651056207) true).map Grid.toRows)
private def box27679_14_gram329_right : Option (Grid 12) := box27679_14_gram329_rightRows.map Grid.ofRows
private theorem box27679_14_gram329_right_eq : splitChild? row27679Orientation.signs box27679_14_gram329_run0 0 0 1 7 (-75293651056207) true = box27679_14_gram329_right := by decide +kernel

private def box27679_14_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram329_left.bind (run row27679Orientation.signs 21 0x547175a35341547175a33270a387a187b781a87198717031a897a397a197a187a1738173987197417341))).map Grid.toRows)
private def box27679_14_gram330_run0 : Option (Grid 12) := box27679_14_gram330_run0Rows.map Grid.ofRows
private theorem box27679_14_gram330_run0_eq : (box27679_14_gram329_left.bind (run row27679Orientation.signs 21 0x547175a35341547175a33270a387a187b781a87198717031a897a397a197a187a1738173987197417341)) = box27679_14_gram330_run0 := by decide +kernel

private theorem box27679_14_gram330_run : box27679_14_gram329_left.bind (run row27679Orientation.signs 21 0x547175a35341547175a33270a387a187b781a87198717031a897a397a197a187a1738173987197417341) = box27679_14_gram330_run0 :=
  box27679_14_gram330_run0_eq

private def box27679_14_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram330_run0 0 0 3 4 (147735633575432) false).map Grid.toRows)
private def box27679_14_gram330_left : Option (Grid 12) := box27679_14_gram330_leftRows.map Grid.ofRows
private theorem box27679_14_gram330_left_eq : splitChild? row27679Orientation.signs box27679_14_gram330_run0 0 0 3 4 (147735633575432) false = box27679_14_gram330_left := by decide +kernel

private def box27679_14_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram330_run0 0 0 3 4 (147735633575432) true).map Grid.toRows)
private def box27679_14_gram330_right : Option (Grid 12) := box27679_14_gram330_rightRows.map Grid.ofRows
private theorem box27679_14_gram330_right_eq : splitChild? row27679Orientation.signs box27679_14_gram330_run0 0 0 3 4 (147735633575432) true = box27679_14_gram330_right := by decide +kernel

private def box27679_14_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram330_left.bind (run row27679Orientation.signs 32 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673a2735273a35295715371826153416197a2877596529661a57695a165b18475a3a873a6738273527321737632a871867195715471537182619270327086b9a3976197759661a575a39873a67321737632b67195718471974170313270a397a197a387a18761a575a3b1938193a673817398439143904376327341534170414031))).map Grid.toRows)
private def box27679_14_gram331_run0 : Option (Grid 12) := box27679_14_gram331_run0Rows.map Grid.ofRows
private theorem box27679_14_gram331_run0_eq : (box27679_14_gram330_left.bind (run row27679Orientation.signs 32 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673a2735273a35295715371826153416197a2877596529661a57695a165b18475a3a873a6738273527321737632a871867195715471537182619270327086b9a3976197759661a575a39873a67321737632b67195718471974170313270a397a197a387a18761a575a3b1938193a673817398439143904376327341534170414031)) = box27679_14_gram331_run0 := by decide +kernel

private def box27679_14_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram331_run0.bind (run row27679Orientation.signs 32 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673a2735273a35295715371826153416197a2877596529661a57695a165b18475a3a873a6738273527321737632a871867195715471537182619270327086b9a397))).map Grid.toRows)
private def box27679_14_gram331_run32 : Option (Grid 12) := box27679_14_gram331_run32Rows.map Grid.ofRows
private theorem box27679_14_gram331_run32_eq : (box27679_14_gram331_run0.bind (run row27679Orientation.signs 32 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673a2735273a35295715371826153416197a2877596529661a57695a165b18475a3a873a6738273527321737632a871867195715471537182619270327086b9a397)) = box27679_14_gram331_run32 := by decide +kernel

private def box27679_14_gram331_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram331_run32.bind (run row27679Orientation.signs 18 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673))).map Grid.toRows)
private def box27679_14_gram331_run64 : Option (Grid 12) := box27679_14_gram331_run64Rows.map Grid.ofRows
private theorem box27679_14_gram331_run64_eq : (box27679_14_gram331_run32.bind (run row27679Orientation.signs 18 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673)) = box27679_14_gram331_run64 := by decide +kernel

private theorem box27679_14_gram331_run : box27679_14_gram330_left.bind (run row27679Orientation.signs 82 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673a2735273a35295715371826153416197a2877596529661a57695a165b18475a3a873a6738273527321737632a871867195715471537182619270327086b9a3976197759661a575a39873a67321737632b67195718471974170313270a397a197a387a18761a575a3b1938193a673817398439143904376327341534170414031) = box27679_14_gram331_run64 :=
  run_from_eq row27679Orientation.signs 32 50 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673a2735273a35295715371826153416197a2877596529661a57695a165b18475a3a873a6738273527321737632a871867195715471537182619270327086b9a3976197759661a575a39873a67321737632b67195718471974170313270a397a197a387a18761a575a3b1938193a673817398439143904376327341534170414031 box27679_14_gram331_run0_eq (run_from_eq row27679Orientation.signs 32 18 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673a2735273a35295715371826153416197a2877596529661a57695a165b18475a3a873a6738273527321737632a871867195715471537182619270327086b9a397 box27679_14_gram331_run32_eq (box27679_14_gram331_run64_eq))

def box27679_14_gram331 : Tree 12 := .close 82 0x718381b2b1a2b182a152b281827152718261a287b296529661a521a5926575a3a873a673a2735273a35295715371826153416197a2877596529661a57695a165b18475a3a873a6738273527321737632a871867195715471537182619270327086b9a3976197759661a575a39873a67321737632b67195718471974170313270a397a197a387a18761a575a3b1938193a673817398439143904376327341534170414031
private theorem box27679_14_gram331_checked : box27679_14_gram331.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram330_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram331_run (by decide +kernel)

private def box27679_14_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram330_right.bind (run row27679Orientation.signs 32 0x9572975295719270529695767695926575a352739571a37170515341504175965296a17575a395715471537153419270a397759675a3763295715471974170313270a38775a39143904353717341534170414031))).map Grid.toRows)
private def box27679_14_gram332_run0 : Option (Grid 12) := box27679_14_gram332_run0Rows.map Grid.ofRows
private theorem box27679_14_gram332_run0_eq : (box27679_14_gram330_right.bind (run row27679Orientation.signs 32 0x9572975295719270529695767695926575a352739571a37170515341504175965296a17575a395715471537153419270a397759675a3763295715471974170313270a38775a39143904353717341534170414031)) = box27679_14_gram332_run0 := by decide +kernel

private def box27679_14_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram332_run0.bind (run row27679Orientation.signs 10 0x9572975295719270529695767695926575a35273))).map Grid.toRows)
private def box27679_14_gram332_run32 : Option (Grid 12) := box27679_14_gram332_run32Rows.map Grid.ofRows
private theorem box27679_14_gram332_run32_eq : (box27679_14_gram332_run0.bind (run row27679Orientation.signs 10 0x9572975295719270529695767695926575a35273)) = box27679_14_gram332_run32 := by decide +kernel

private theorem box27679_14_gram332_run : box27679_14_gram330_right.bind (run row27679Orientation.signs 42 0x9572975295719270529695767695926575a352739571a37170515341504175965296a17575a395715471537153419270a397759675a3763295715471974170313270a38775a39143904353717341534170414031) = box27679_14_gram332_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x9572975295719270529695767695926575a352739571a37170515341504175965296a17575a395715471537153419270a397759675a3763295715471974170313270a38775a39143904353717341534170414031 box27679_14_gram332_run0_eq (box27679_14_gram332_run32_eq)

def box27679_14_gram332 : Tree 12 := .close 42 0x9572975295719270529695767695926575a352739571a37170515341504175965296a17575a395715471537153419270a397759675a3763295715471974170313270a38775a39143904353717341534170414031
private theorem box27679_14_gram332_checked : box27679_14_gram332.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram330_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram332_run (by decide +kernel)

def box27679_14_gram330 : Tree 12 := .split 21 0x547175a35341547175a33270a387a187b781a87198717031a897a397a197a187a1738173987197417341 3 4 (147735633575432) box27679_14_gram331 box27679_14_gram332
private theorem box27679_14_gram330_checked : box27679_14_gram330.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram329_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram330_run box27679_14_gram330_left_eq box27679_14_gram330_right_eq box27679_14_gram331_checked box27679_14_gram332_checked

private def box27679_14_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram329_right.bind (run row27679Orientation.signs 18 0x547175a33270a387a871987153417031a897a397a197a187a17381739871547197417341))).map Grid.toRows)
private def box27679_14_gram333_run0 : Option (Grid 12) := box27679_14_gram333_run0Rows.map Grid.ofRows
private theorem box27679_14_gram333_run0_eq : (box27679_14_gram329_right.bind (run row27679Orientation.signs 18 0x547175a33270a387a871987153417031a897a397a197a187a17381739871547197417341)) = box27679_14_gram333_run0 := by decide +kernel

private theorem box27679_14_gram333_run : box27679_14_gram329_right.bind (run row27679Orientation.signs 18 0x547175a33270a387a871987153417031a897a397a197a187a17381739871547197417341) = box27679_14_gram333_run0 :=
  box27679_14_gram333_run0_eq

private def box27679_14_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram333_run0 0 0 3 4 (147735633575432) false).map Grid.toRows)
private def box27679_14_gram333_left : Option (Grid 12) := box27679_14_gram333_leftRows.map Grid.ofRows
private theorem box27679_14_gram333_left_eq : splitChild? row27679Orientation.signs box27679_14_gram333_run0 0 0 3 4 (147735633575432) false = box27679_14_gram333_left := by decide +kernel

private def box27679_14_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram333_run0 0 0 3 4 (147735633575432) true).map Grid.toRows)
private def box27679_14_gram333_right : Option (Grid 12) := box27679_14_gram333_rightRows.map Grid.ofRows
private theorem box27679_14_gram333_right_eq : splitChild? row27679Orientation.signs box27679_14_gram333_run0 0 0 3 4 (147735633575432) true = box27679_14_gram333_right := by decide +kernel

private def box27679_14_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram333_left.bind (run row27679Orientation.signs 32 0x72512197529621a59275926575a3a2735273a352957153715341a28775965296769575a3827352737632a87195715471537182619270327086b9a3976197759661a5a16575a381939873a6737632b68186719571974170313270a3976197a387a18775a3b193819386738173217398439143904376327341534170414031))).map Grid.toRows)
private def box27679_14_gram334_run0 : Option (Grid 12) := box27679_14_gram334_run0Rows.map Grid.ofRows
private theorem box27679_14_gram334_run0_eq : (box27679_14_gram333_left.bind (run row27679Orientation.signs 32 0x72512197529621a59275926575a3a2735273a352957153715341a28775965296769575a3827352737632a87195715471537182619270327086b9a3976197759661a5a16575a381939873a6737632b68186719571974170313270a3976197a387a18775a3b193819386738173217398439143904376327341534170414031)) = box27679_14_gram334_run0 := by decide +kernel

private def box27679_14_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram334_run0.bind (run row27679Orientation.signs 31 0x72512197529621a59275926575a3a2735273a352957153715341a28775965296769575a3827352737632a87195715471537182619270327086b9a3976197))).map Grid.toRows)
private def box27679_14_gram334_run32 : Option (Grid 12) := box27679_14_gram334_run32Rows.map Grid.ofRows
private theorem box27679_14_gram334_run32_eq : (box27679_14_gram334_run0.bind (run row27679Orientation.signs 31 0x72512197529621a59275926575a3a2735273a352957153715341a28775965296769575a3827352737632a87195715471537182619270327086b9a3976197)) = box27679_14_gram334_run32 := by decide +kernel

private theorem box27679_14_gram334_run : box27679_14_gram333_left.bind (run row27679Orientation.signs 63 0x72512197529621a59275926575a3a2735273a352957153715341a28775965296769575a3827352737632a87195715471537182619270327086b9a3976197759661a5a16575a381939873a6737632b68186719571974170313270a3976197a387a18775a3b193819386738173217398439143904376327341534170414031) = box27679_14_gram334_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0x72512197529621a59275926575a3a2735273a352957153715341a28775965296769575a3827352737632a87195715471537182619270327086b9a3976197759661a5a16575a381939873a6737632b68186719571974170313270a3976197a387a18775a3b193819386738173217398439143904376327341534170414031 box27679_14_gram334_run0_eq (box27679_14_gram334_run32_eq)

def box27679_14_gram334 : Tree 12 := .close 63 0x72512197529621a59275926575a3a2735273a352957153715341a28775965296769575a3827352737632a87195715471537182619270327086b9a3976197759661a5a16575a381939873a6737632b68186719571974170313270a3976197a387a18775a3b193819386738173217398439143904376327341534170414031
private theorem box27679_14_gram334_checked : box27679_14_gram334.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram333_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram334_run (by decide +kernel)

private def box27679_14_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram333_right.bind (run row27679Orientation.signs 32 0x21969276217661a57695a675927575a3a6735273763275329571a37153413270619775965296a17575a35273957154715371705153419270a397759675a3763295715471974170313270a387a18775a3817321739143904373415341704150414031))).map Grid.toRows)
private def box27679_14_gram335_run0 : Option (Grid 12) := box27679_14_gram335_run0Rows.map Grid.ofRows
private theorem box27679_14_gram335_run0_eq : (box27679_14_gram333_right.bind (run row27679Orientation.signs 32 0x21969276217661a57695a675927575a3a6735273763275329571a37153413270619775965296a17575a35273957154715371705153419270a397759675a3763295715471974170313270a387a18775a3817321739143904373415341704150414031)) = box27679_14_gram335_run0 := by decide +kernel

private def box27679_14_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram335_run0.bind (run row27679Orientation.signs 17 0x21969276217661a57695a675927575a3a6735273763275329571a371534132706197))).map Grid.toRows)
private def box27679_14_gram335_run32 : Option (Grid 12) := box27679_14_gram335_run32Rows.map Grid.ofRows
private theorem box27679_14_gram335_run32_eq : (box27679_14_gram335_run0.bind (run row27679Orientation.signs 17 0x21969276217661a57695a675927575a3a6735273763275329571a371534132706197)) = box27679_14_gram335_run32 := by decide +kernel

private theorem box27679_14_gram335_run : box27679_14_gram333_right.bind (run row27679Orientation.signs 49 0x21969276217661a57695a675927575a3a6735273763275329571a37153413270619775965296a17575a35273957154715371705153419270a397759675a3763295715471974170313270a387a18775a3817321739143904373415341704150414031) = box27679_14_gram335_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0x21969276217661a57695a675927575a3a6735273763275329571a37153413270619775965296a17575a35273957154715371705153419270a397759675a3763295715471974170313270a387a18775a3817321739143904373415341704150414031 box27679_14_gram335_run0_eq (box27679_14_gram335_run32_eq)

def box27679_14_gram335 : Tree 12 := .close 49 0x21969276217661a57695a675927575a3a6735273763275329571a37153413270619775965296a17575a35273957154715371705153419270a397759675a3763295715471974170313270a387a18775a3817321739143904373415341704150414031
private theorem box27679_14_gram335_checked : box27679_14_gram335.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram333_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram335_run (by decide +kernel)

def box27679_14_gram333 : Tree 12 := .split 18 0x547175a33270a387a871987153417031a897a397a197a187a17381739871547197417341 3 4 (147735633575432) box27679_14_gram334 box27679_14_gram335
private theorem box27679_14_gram333_checked : box27679_14_gram333.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram329_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram333_run box27679_14_gram333_left_eq box27679_14_gram333_right_eq box27679_14_gram334_checked box27679_14_gram335_checked

def box27679_14_gram329 : Tree 12 := .split 7 0xa897a39797419831a38791437341 1 7 (-75293651056207) box27679_14_gram330 box27679_14_gram333
private theorem box27679_14_gram329_checked : box27679_14_gram329.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram328_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram329_run box27679_14_gram329_left_eq box27679_14_gram329_right_eq box27679_14_gram330_checked box27679_14_gram333_checked

private def box27679_14_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram328_right.bind (run row27679Orientation.signs 3 0x819398439143))).map Grid.toRows)
private def box27679_14_gram336_run0 : Option (Grid 12) := box27679_14_gram336_run0Rows.map Grid.ofRows
private theorem box27679_14_gram336_run0_eq : (box27679_14_gram328_right.bind (run row27679Orientation.signs 3 0x819398439143)) = box27679_14_gram336_run0 := by decide +kernel

private theorem box27679_14_gram336_run : box27679_14_gram328_right.bind (run row27679Orientation.signs 3 0x819398439143) = box27679_14_gram336_run0 :=
  box27679_14_gram336_run0_eq

private def box27679_14_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram336_run0 0 0 1 7 (-75293651056207) false).map Grid.toRows)
private def box27679_14_gram336_left : Option (Grid 12) := box27679_14_gram336_leftRows.map Grid.ofRows
private theorem box27679_14_gram336_left_eq : splitChild? row27679Orientation.signs box27679_14_gram336_run0 0 0 1 7 (-75293651056207) false = box27679_14_gram336_left := by decide +kernel

private def box27679_14_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram336_run0 0 0 1 7 (-75293651056207) true).map Grid.toRows)
private def box27679_14_gram336_right : Option (Grid 12) := box27679_14_gram336_rightRows.map Grid.ofRows
private theorem box27679_14_gram336_right_eq : splitChild? row27679Orientation.signs box27679_14_gram336_run0 0 0 1 7 (-75293651056207) true = box27679_14_gram336_right := by decide +kernel

private def box27679_14_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram336_left.bind (run row27679Orientation.signs 14 0x547175a3a871a387a1873270a89798717031a397a197817397417341))).map Grid.toRows)
private def box27679_14_gram337_run0 : Option (Grid 12) := box27679_14_gram337_run0Rows.map Grid.ofRows
private theorem box27679_14_gram337_run0_eq : (box27679_14_gram336_left.bind (run row27679Orientation.signs 14 0x547175a3a871a387a1873270a89798717031a397a197817397417341)) = box27679_14_gram337_run0 := by decide +kernel

private theorem box27679_14_gram337_run : box27679_14_gram336_left.bind (run row27679Orientation.signs 14 0x547175a3a871a387a1873270a89798717031a397a197817397417341) = box27679_14_gram337_run0 :=
  box27679_14_gram337_run0_eq

private def box27679_14_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram337_run0 0 0 3 4 (152435321652254) false).map Grid.toRows)
private def box27679_14_gram337_left : Option (Grid 12) := box27679_14_gram337_leftRows.map Grid.ofRows
private theorem box27679_14_gram337_left_eq : splitChild? row27679Orientation.signs box27679_14_gram337_run0 0 0 3 4 (152435321652254) false = box27679_14_gram337_left := by decide +kernel

private def box27679_14_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram337_run0 0 0 3 4 (152435321652254) true).map Grid.toRows)
private def box27679_14_gram337_right : Option (Grid 12) := box27679_14_gram337_rightRows.map Grid.ofRows
private theorem box27679_14_gram337_right_eq : splitChild? row27679Orientation.signs box27679_14_gram337_run0 0 0 3 4 (152435321652254) true = box27679_14_gram337_right := by decide +kernel

private def box27679_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram337_left.bind (run row27679Orientation.signs 32 0x9752957192705296926575a35273a3529571537170515341504175965296769575a3a273527395715471a371537192707596a16575a3a67376329571974170313270a3976197a38775a39143904376327341534170414031))).map Grid.toRows)
private def box27679_14_gram338_run0 : Option (Grid 12) := box27679_14_gram338_run0Rows.map Grid.ofRows
private theorem box27679_14_gram338_run0_eq : (box27679_14_gram337_left.bind (run row27679Orientation.signs 32 0x9752957192705296926575a35273a3529571537170515341504175965296769575a3a273527395715471a371537192707596a16575a3a67376329571974170313270a3976197a38775a39143904376327341534170414031)) = box27679_14_gram338_run0 := by decide +kernel

private def box27679_14_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram338_run0.bind (run row27679Orientation.signs 12 0x9752957192705296926575a35273a3529571537170515341))).map Grid.toRows)
private def box27679_14_gram338_run32 : Option (Grid 12) := box27679_14_gram338_run32Rows.map Grid.ofRows
private theorem box27679_14_gram338_run32_eq : (box27679_14_gram338_run0.bind (run row27679Orientation.signs 12 0x9752957192705296926575a35273a3529571537170515341)) = box27679_14_gram338_run32 := by decide +kernel

private theorem box27679_14_gram338_run : box27679_14_gram337_left.bind (run row27679Orientation.signs 44 0x9752957192705296926575a35273a3529571537170515341504175965296769575a3a273527395715471a371537192707596a16575a3a67376329571974170313270a3976197a38775a39143904376327341534170414031) = box27679_14_gram338_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x9752957192705296926575a35273a3529571537170515341504175965296769575a3a273527395715471a371537192707596a16575a3a67376329571974170313270a3976197a38775a39143904376327341534170414031 box27679_14_gram338_run0_eq (box27679_14_gram338_run32_eq)

def box27679_14_gram338 : Tree 12 := .close 44 0x9752957192705296926575a35273a3529571537170515341504175965296769575a3a273527395715471a371537192707596a16575a3a67376329571974170313270a3976197a38775a39143904376327341534170414031
private theorem box27679_14_gram338_checked : box27679_14_gram338.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram337_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram338_run (by decide +kernel)

private def box27679_14_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram337_right.bind (run row27679Orientation.signs 32 0x71527532537121977596529621a57695a175926575a3a273527375329571a371537153415296a17575a3753295715471a37153715341927075965296a16575a3a67352737632957154719741927032706197a387a18775a39143904376327341534170414031))).map Grid.toRows)
private def box27679_14_gram339_run0 : Option (Grid 12) := box27679_14_gram339_run0Rows.map Grid.ofRows
private theorem box27679_14_gram339_run0_eq : (box27679_14_gram337_right.bind (run row27679Orientation.signs 32 0x71527532537121977596529621a57695a175926575a3a273527375329571a371537153415296a17575a3753295715471a37153715341927075965296a16575a3a67352737632957154719741927032706197a387a18775a39143904376327341534170414031)) = box27679_14_gram339_run0 := by decide +kernel

private def box27679_14_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram339_run0.bind (run row27679Orientation.signs 19 0x71527532537121977596529621a57695a175926575a3a273527375329571a371537153415296))).map Grid.toRows)
private def box27679_14_gram339_run32 : Option (Grid 12) := box27679_14_gram339_run32Rows.map Grid.ofRows
private theorem box27679_14_gram339_run32_eq : (box27679_14_gram339_run0.bind (run row27679Orientation.signs 19 0x71527532537121977596529621a57695a175926575a3a273527375329571a371537153415296)) = box27679_14_gram339_run32 := by decide +kernel

private theorem box27679_14_gram339_run : box27679_14_gram337_right.bind (run row27679Orientation.signs 51 0x71527532537121977596529621a57695a175926575a3a273527375329571a371537153415296a17575a3753295715471a37153715341927075965296a16575a3a67352737632957154719741927032706197a387a18775a39143904376327341534170414031) = box27679_14_gram339_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x71527532537121977596529621a57695a175926575a3a273527375329571a371537153415296a17575a3753295715471a37153715341927075965296a16575a3a67352737632957154719741927032706197a387a18775a39143904376327341534170414031 box27679_14_gram339_run0_eq (box27679_14_gram339_run32_eq)

def box27679_14_gram339 : Tree 12 := .close 51 0x71527532537121977596529621a57695a175926575a3a273527375329571a371537153415296a17575a3753295715471a37153715341927075965296a16575a3a67352737632957154719741927032706197a387a18775a39143904376327341534170414031
private theorem box27679_14_gram339_checked : box27679_14_gram339.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram337_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram339_run (by decide +kernel)

def box27679_14_gram337 : Tree 12 := .split 14 0x547175a3a871a387a1873270a89798717031a397a197817397417341 3 4 (152435321652254) box27679_14_gram338 box27679_14_gram339
private theorem box27679_14_gram337_checked : box27679_14_gram337.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram336_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram337_run box27679_14_gram337_left_eq box27679_14_gram337_right_eq box27679_14_gram338_checked box27679_14_gram339_checked

private def box27679_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram336_right.bind (run row27679Orientation.signs 13 0x547175a3a8713270a387a1877031a897a397a197987197417341))).map Grid.toRows)
private def box27679_14_gram340_run0 : Option (Grid 12) := box27679_14_gram340_run0Rows.map Grid.ofRows
private theorem box27679_14_gram340_run0_eq : (box27679_14_gram336_right.bind (run row27679Orientation.signs 13 0x547175a3a8713270a387a1877031a897a397a197987197417341)) = box27679_14_gram340_run0 := by decide +kernel

private theorem box27679_14_gram340_run : box27679_14_gram336_right.bind (run row27679Orientation.signs 13 0x547175a3a8713270a387a1877031a897a397a197987197417341) = box27679_14_gram340_run0 :=
  box27679_14_gram340_run0_eq

private def box27679_14_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram340_run0 0 0 3 4 (152435321652254) false).map Grid.toRows)
private def box27679_14_gram340_left : Option (Grid 12) := box27679_14_gram340_leftRows.map Grid.ofRows
private theorem box27679_14_gram340_left_eq : splitChild? row27679Orientation.signs box27679_14_gram340_run0 0 0 3 4 (152435321652254) false = box27679_14_gram340_left := by decide +kernel

private def box27679_14_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram340_run0 0 0 3 4 (152435321652254) true).map Grid.toRows)
private def box27679_14_gram340_right : Option (Grid 12) := box27679_14_gram340_rightRows.map Grid.ofRows
private theorem box27679_14_gram340_right_eq : splitChild? row27679Orientation.signs box27679_14_gram340_run0 0 0 3 4 (152435321652254) true = box27679_14_gram340_right := by decide +kernel

private def box27679_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram340_left.bind (run row27679Orientation.signs 32 0x219661a5a67592759765926575a352732173a3527532957153715341759652969576769575a3a2735273763295715471a37153715341927032707596a16575a3a673763295715471974170313270a3976197a387a18775a381739143904376327341534170414031))).map Grid.toRows)
private def box27679_14_gram341_run0 : Option (Grid 12) := box27679_14_gram341_run0Rows.map Grid.ofRows
private theorem box27679_14_gram341_run0_eq : (box27679_14_gram340_left.bind (run row27679Orientation.signs 32 0x219661a5a67592759765926575a352732173a3527532957153715341759652969576769575a3a2735273763295715471a37153715341927032707596a16575a3a673763295715471974170313270a3976197a387a18775a381739143904376327341534170414031)) = box27679_14_gram341_run0 := by decide +kernel

private def box27679_14_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram341_run0.bind (run row27679Orientation.signs 20 0x219661a5a67592759765926575a352732173a3527532957153715341759652969576769575a3a273))).map Grid.toRows)
private def box27679_14_gram341_run32 : Option (Grid 12) := box27679_14_gram341_run32Rows.map Grid.ofRows
private theorem box27679_14_gram341_run32_eq : (box27679_14_gram341_run0.bind (run row27679Orientation.signs 20 0x219661a5a67592759765926575a352732173a3527532957153715341759652969576769575a3a273)) = box27679_14_gram341_run32 := by decide +kernel

private theorem box27679_14_gram341_run : box27679_14_gram340_left.bind (run row27679Orientation.signs 52 0x219661a5a67592759765926575a352732173a3527532957153715341759652969576769575a3a2735273763295715471a37153715341927032707596a16575a3a673763295715471974170313270a3976197a387a18775a381739143904376327341534170414031) = box27679_14_gram341_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0x219661a5a67592759765926575a352732173a3527532957153715341759652969576769575a3a2735273763295715471a37153715341927032707596a16575a3a673763295715471974170313270a3976197a387a18775a381739143904376327341534170414031 box27679_14_gram341_run0_eq (box27679_14_gram341_run32_eq)

def box27679_14_gram341 : Tree 12 := .close 52 0x219661a5a67592759765926575a352732173a3527532957153715341759652969576769575a3a2735273763295715471a37153715341927032707596a16575a3a673763295715471974170313270a3976197a387a18775a381739143904376327341534170414031
private theorem box27679_14_gram341_checked : box27679_14_gram341.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram340_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram341_run (by decide +kernel)

private def box27679_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram340_right.bind (run row27679Orientation.signs 32 0x976176216197219761a521a57695a675a1759765926575a3a273527375329571a371537153415296a17575a352737632753295715471a371537153419270327075965296a16575a3a67352737632957154719741703192703270a3976197a387a18775a39143904376327341534170414031))).map Grid.toRows)
private def box27679_14_gram342_run0 : Option (Grid 12) := box27679_14_gram342_run0Rows.map Grid.ofRows
private theorem box27679_14_gram342_run0_eq : (box27679_14_gram340_right.bind (run row27679Orientation.signs 32 0x976176216197219761a521a57695a675a1759765926575a3a273527375329571a371537153415296a17575a352737632753295715471a371537153419270327075965296a16575a3a67352737632957154719741703192703270a3976197a387a18775a39143904376327341534170414031)) = box27679_14_gram342_run0 := by decide +kernel

private def box27679_14_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram342_run0.bind (run row27679Orientation.signs 25 0x976176216197219761a521a57695a675a1759765926575a3a273527375329571a371537153415296a17575a3527376327532))).map Grid.toRows)
private def box27679_14_gram342_run32 : Option (Grid 12) := box27679_14_gram342_run32Rows.map Grid.ofRows
private theorem box27679_14_gram342_run32_eq : (box27679_14_gram342_run0.bind (run row27679Orientation.signs 25 0x976176216197219761a521a57695a675a1759765926575a3a273527375329571a371537153415296a17575a3527376327532)) = box27679_14_gram342_run32 := by decide +kernel

private theorem box27679_14_gram342_run : box27679_14_gram340_right.bind (run row27679Orientation.signs 57 0x976176216197219761a521a57695a675a1759765926575a3a273527375329571a371537153415296a17575a352737632753295715471a371537153419270327075965296a16575a3a67352737632957154719741703192703270a3976197a387a18775a39143904376327341534170414031) = box27679_14_gram342_run32 :=
  run_from_eq row27679Orientation.signs 32 25 0x976176216197219761a521a57695a675a1759765926575a3a273527375329571a371537153415296a17575a352737632753295715471a371537153419270327075965296a16575a3a67352737632957154719741703192703270a3976197a387a18775a39143904376327341534170414031 box27679_14_gram342_run0_eq (box27679_14_gram342_run32_eq)

def box27679_14_gram342 : Tree 12 := .close 57 0x976176216197219761a521a57695a675a1759765926575a3a273527375329571a371537153415296a17575a352737632753295715471a371537153419270327075965296a16575a3a67352737632957154719741703192703270a3976197a387a18775a39143904376327341534170414031
private theorem box27679_14_gram342_checked : box27679_14_gram342.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram340_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram342_run (by decide +kernel)

def box27679_14_gram340 : Tree 12 := .split 13 0x547175a3a8713270a387a1877031a897a397a197987197417341 3 4 (152435321652254) box27679_14_gram341 box27679_14_gram342
private theorem box27679_14_gram340_checked : box27679_14_gram340.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram336_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram340_run box27679_14_gram340_left_eq box27679_14_gram340_right_eq box27679_14_gram341_checked box27679_14_gram342_checked

def box27679_14_gram336 : Tree 12 := .split 3 0x819398439143 1 7 (-75293651056207) box27679_14_gram337 box27679_14_gram340
private theorem box27679_14_gram336_checked : box27679_14_gram336.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram328_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram336_run box27679_14_gram336_left_eq box27679_14_gram336_right_eq box27679_14_gram337_checked box27679_14_gram340_checked

def box27679_14_gram328 : Tree 12 := .split 0 0x0 3 4 (150085477613843) box27679_14_gram329 box27679_14_gram336
theorem box27679_14_gram328_checked : box27679_14_gram328.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram327_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram328_run box27679_14_gram328_left_eq box27679_14_gram328_right_eq box27679_14_gram329_checked box27679_14_gram336_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
