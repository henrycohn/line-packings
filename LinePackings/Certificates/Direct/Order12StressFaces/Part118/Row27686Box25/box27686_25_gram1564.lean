module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1550_right.bind (run row27686Orientation.signs 3 0x3270a2737031))).map Grid.toRows)
private def box27686_25_gram1564_run0 : Option (Grid 12) := box27686_25_gram1564_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1564_run0_eq : (box27686_25_gram1550_right.bind (run row27686Orientation.signs 3 0x3270a2737031)) = box27686_25_gram1564_run0 := by decide +kernel

private theorem box27686_25_gram1564_run : box27686_25_gram1550_right.bind (run row27686Orientation.signs 3 0x3270a2737031) = box27686_25_gram1564_run0 :=
  box27686_25_gram1564_run0_eq

private def box27686_25_gram1564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1564_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1564_left : Option (Grid 12) := box27686_25_gram1564_leftRows.map Grid.ofRows
private theorem box27686_25_gram1564_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1564_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1564_left := by decide +kernel

private def box27686_25_gram1564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1564_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1564_right : Option (Grid 12) := box27686_25_gram1564_rightRows.map Grid.ofRows
private theorem box27686_25_gram1564_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1564_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1564_right := by decide +kernel

private def box27686_25_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1564_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_25_gram1565_run0 : Option (Grid 12) := box27686_25_gram1565_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1565_run0_eq : (box27686_25_gram1564_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram1565_run0 := by decide +kernel

private theorem box27686_25_gram1565_run : box27686_25_gram1564_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram1565_run0 :=
  box27686_25_gram1565_run0_eq

private def box27686_25_gram1565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1565_run0 0 0 3 7 (108234162929868) false).map Grid.toRows)
private def box27686_25_gram1565_left : Option (Grid 12) := box27686_25_gram1565_leftRows.map Grid.ofRows
private theorem box27686_25_gram1565_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1565_run0 0 0 3 7 (108234162929868) false = box27686_25_gram1565_left := by decide +kernel

private def box27686_25_gram1565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1565_run0 0 0 3 7 (108234162929868) true).map Grid.toRows)
private def box27686_25_gram1565_right : Option (Grid 12) := box27686_25_gram1565_rightRows.map Grid.ofRows
private theorem box27686_25_gram1565_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1565_run0 0 0 3 7 (108234162929868) true = box27686_25_gram1565_right := by decide +kernel

private def box27686_25_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1565_left.bind (run row27686Orientation.signs 9 0x76533270632032a76072a371537170313270))).map Grid.toRows)
private def box27686_25_gram1566_run0 : Option (Grid 12) := box27686_25_gram1566_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1566_run0_eq : (box27686_25_gram1565_left.bind (run row27686Orientation.signs 9 0x76533270632032a76072a371537170313270)) = box27686_25_gram1566_run0 := by decide +kernel

private theorem box27686_25_gram1566_run : box27686_25_gram1565_left.bind (run row27686Orientation.signs 9 0x76533270632032a76072a371537170313270) = box27686_25_gram1566_run0 :=
  box27686_25_gram1566_run0_eq

private def box27686_25_gram1566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1566_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1566_left : Option (Grid 12) := box27686_25_gram1566_leftRows.map Grid.ofRows
private theorem box27686_25_gram1566_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1566_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1566_left := by decide +kernel

private def box27686_25_gram1566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1566_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1566_right : Option (Grid 12) := box27686_25_gram1566_rightRows.map Grid.ofRows
private theorem box27686_25_gram1566_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1566_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1566_right := by decide +kernel

private def box27686_25_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1566_left.bind (run row27686Orientation.signs 32 0x8621618086b996b896758675617560848673645398436471954185414031762184a082a061a5849397838573817321738073a65391436472635242a1547153714371a271403198a063703270a94043a732a787a352732173a073807376536372a072607287a175a1a471a371637153717031))).map Grid.toRows)
private def box27686_25_gram1567_run0 : Option (Grid 12) := box27686_25_gram1567_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1567_run0_eq : (box27686_25_gram1566_left.bind (run row27686Orientation.signs 32 0x8621618086b996b896758675617560848673645398436471954185414031762184a082a061a5849397838573817321738073a65391436472635242a1547153714371a271403198a063703270a94043a732a787a352732173a073807376536372a072607287a175a1a471a371637153717031)) = box27686_25_gram1567_run0 := by decide +kernel

private def box27686_25_gram1567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1567_run0.bind (run row27686Orientation.signs 25 0x8621618086b996b896758675617560848673645398436471954185414031762184a082a061a5849397838573817321738073))).map Grid.toRows)
private def box27686_25_gram1567_run32 : Option (Grid 12) := box27686_25_gram1567_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1567_run32_eq : (box27686_25_gram1567_run0.bind (run row27686Orientation.signs 25 0x8621618086b996b896758675617560848673645398436471954185414031762184a082a061a5849397838573817321738073)) = box27686_25_gram1567_run32 := by decide +kernel

private theorem box27686_25_gram1567_run : box27686_25_gram1566_left.bind (run row27686Orientation.signs 57 0x8621618086b996b896758675617560848673645398436471954185414031762184a082a061a5849397838573817321738073a65391436472635242a1547153714371a271403198a063703270a94043a732a787a352732173a073807376536372a072607287a175a1a471a371637153717031) = box27686_25_gram1567_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x8621618086b996b896758675617560848673645398436471954185414031762184a082a061a5849397838573817321738073a65391436472635242a1547153714371a271403198a063703270a94043a732a787a352732173a073807376536372a072607287a175a1a471a371637153717031 box27686_25_gram1567_run0_eq (box27686_25_gram1567_run32_eq)

def box27686_25_gram1567 : Tree 12 := .close 57 0x8621618086b996b896758675617560848673645398436471954185414031762184a082a061a5849397838573817321738073a65391436472635242a1547153714371a271403198a063703270a94043a732a787a352732173a073807376536372a072607287a175a1a471a371637153717031
private theorem box27686_25_gram1567_checked : box27686_25_gram1567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1566_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1567_run (by decide +kernel)

private def box27686_25_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1566_right.bind (run row27686Orientation.signs 32 0x81628132826182a086b996b821a796758675617597838671a2719741954176219830213021a761a58573a27381738073a653914390436352547153713270632043a732a787a35273a073a072607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1568_run0 : Option (Grid 12) := box27686_25_gram1568_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1568_run0_eq : (box27686_25_gram1566_right.bind (run row27686Orientation.signs 32 0x81628132826182a086b996b821a796758675617597838671a2719741954176219830213021a761a58573a27381738073a653914390436352547153713270632043a732a787a35273a073a072607275a1a471a371537143717031)) = box27686_25_gram1568_run0 := by decide +kernel

private def box27686_25_gram1568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1568_run0.bind (run row27686Orientation.signs 13 0x81628132826182a086b996b821a796758675617597838671a271))).map Grid.toRows)
private def box27686_25_gram1568_run32 : Option (Grid 12) := box27686_25_gram1568_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1568_run32_eq : (box27686_25_gram1568_run0.bind (run row27686Orientation.signs 13 0x81628132826182a086b996b821a796758675617597838671a271)) = box27686_25_gram1568_run32 := by decide +kernel

private theorem box27686_25_gram1568_run : box27686_25_gram1566_right.bind (run row27686Orientation.signs 45 0x81628132826182a086b996b821a796758675617597838671a2719741954176219830213021a761a58573a27381738073a653914390436352547153713270632043a732a787a35273a073a072607275a1a471a371537143717031) = box27686_25_gram1568_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x81628132826182a086b996b821a796758675617597838671a2719741954176219830213021a761a58573a27381738073a653914390436352547153713270632043a732a787a35273a073a072607275a1a471a371537143717031 box27686_25_gram1568_run0_eq (box27686_25_gram1568_run32_eq)

def box27686_25_gram1568 : Tree 12 := .close 45 0x81628132826182a086b996b821a796758675617597838671a2719741954176219830213021a761a58573a27381738073a653914390436352547153713270632043a732a787a35273a073a072607275a1a471a371537143717031
private theorem box27686_25_gram1568_checked : box27686_25_gram1568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1566_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1568_run (by decide +kernel)

def box27686_25_gram1566 : Tree 12 := .split 9 0x76533270632032a76072a371537170313270 1 7 (-32805470775377) box27686_25_gram1567 box27686_25_gram1568
private theorem box27686_25_gram1566_checked : box27686_25_gram1566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1565_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1566_run box27686_25_gram1566_left_eq box27686_25_gram1566_right_eq box27686_25_gram1567_checked box27686_25_gram1568_checked

private def box27686_25_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1565_right.bind (run row27686Orientation.signs 9 0x6021213061203270213032a76072a3717031))).map Grid.toRows)
private def box27686_25_gram1569_run0 : Option (Grid 12) := box27686_25_gram1569_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1569_run0_eq : (box27686_25_gram1565_right.bind (run row27686Orientation.signs 9 0x6021213061203270213032a76072a3717031)) = box27686_25_gram1569_run0 := by decide +kernel

private theorem box27686_25_gram1569_run : box27686_25_gram1565_right.bind (run row27686Orientation.signs 9 0x6021213061203270213032a76072a3717031) = box27686_25_gram1569_run0 :=
  box27686_25_gram1569_run0_eq

private def box27686_25_gram1569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1569_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1569_left : Option (Grid 12) := box27686_25_gram1569_leftRows.map Grid.ofRows
private theorem box27686_25_gram1569_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1569_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1569_left := by decide +kernel

private def box27686_25_gram1569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1569_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1569_right : Option (Grid 12) := box27686_25_gram1569_rightRows.map Grid.ofRows
private theorem box27686_25_gram1569_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1569_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1569_right := by decide +kernel

private def box27686_25_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1569_left.bind (run row27686Orientation.signs 32 0x649096806480846086b996b89675867560849753984390436471954185414031762184a08640213061a581738073a6536453914376929672635252a1857154715371437152714051974184a092a021a03270a9409830632043a732a787a3a073807350736472a072607287a175a142a1a4715471a37163715371a27197317031))).map Grid.toRows)
private def box27686_25_gram1570_run0 : Option (Grid 12) := box27686_25_gram1570_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1570_run0_eq : (box27686_25_gram1569_left.bind (run row27686Orientation.signs 32 0x649096806480846086b996b89675867560849753984390436471954185414031762184a08640213061a581738073a6536453914376929672635252a1857154715371437152714051974184a092a021a03270a9409830632043a732a787a3a073807350736472a072607287a175a142a1a4715471a37163715371a27197317031)) = box27686_25_gram1570_run0 := by decide +kernel

private def box27686_25_gram1570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1570_run0.bind (run row27686Orientation.signs 32 0x649096806480846086b996b89675867560849753984390436471954185414031762184a08640213061a581738073a6536453914376929672635252a185715471))).map Grid.toRows)
private def box27686_25_gram1570_run32 : Option (Grid 12) := box27686_25_gram1570_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1570_run32_eq : (box27686_25_gram1570_run0.bind (run row27686Orientation.signs 32 0x649096806480846086b996b89675867560849753984390436471954185414031762184a08640213061a581738073a6536453914376929672635252a185715471)) = box27686_25_gram1570_run32 := by decide +kernel

private theorem box27686_25_gram1570_run : box27686_25_gram1569_left.bind (run row27686Orientation.signs 64 0x649096806480846086b996b89675867560849753984390436471954185414031762184a08640213061a581738073a6536453914376929672635252a1857154715371437152714051974184a092a021a03270a9409830632043a732a787a3a073807350736472a072607287a175a142a1a4715471a37163715371a27197317031) = box27686_25_gram1570_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x649096806480846086b996b89675867560849753984390436471954185414031762184a08640213061a581738073a6536453914376929672635252a1857154715371437152714051974184a092a021a03270a9409830632043a732a787a3a073807350736472a072607287a175a142a1a4715471a37163715371a27197317031 box27686_25_gram1570_run0_eq (box27686_25_gram1570_run32_eq)

def box27686_25_gram1570 : Tree 12 := .close 64 0x649096806480846086b996b89675867560849753984390436471954185414031762184a08640213061a581738073a6536453914376929672635252a1857154715371437152714051974184a092a021a03270a9409830632043a732a787a3a073807350736472a072607287a175a142a1a4715471a37163715371a27197317031
private theorem box27686_25_gram1570_checked : box27686_25_gram1570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1569_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1570_run (by decide +kernel)

private def box27686_25_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1569_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838671957176219830213021a761a585738073a6539143904363525371a271527132702130632032a721a787a375a1a3714371a27197317031))).map Grid.toRows)
private def box27686_25_gram1571_run0 : Option (Grid 12) := box27686_25_gram1571_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1571_run0_eq : (box27686_25_gram1569_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838671957176219830213021a761a585738073a6539143904363525371a271527132702130632032a721a787a375a1a3714371a27197317031)) = box27686_25_gram1571_run0 := by decide +kernel

private def box27686_25_gram1571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1571_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_25_gram1571_run32 : Option (Grid 12) := box27686_25_gram1571_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1571_run32_eq : (box27686_25_gram1571_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_25_gram1571_run32 := by decide +kernel

private theorem box27686_25_gram1571_run : box27686_25_gram1569_right.bind (run row27686Orientation.signs 34 0x86b996b898b69675867597838671957176219830213021a761a585738073a6539143904363525371a271527132702130632032a721a787a375a1a3714371a27197317031) = box27686_25_gram1571_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b69675867597838671957176219830213021a761a585738073a6539143904363525371a271527132702130632032a721a787a375a1a3714371a27197317031 box27686_25_gram1571_run0_eq (box27686_25_gram1571_run32_eq)

def box27686_25_gram1571 : Tree 12 := .close 34 0x86b996b898b69675867597838671957176219830213021a761a585738073a6539143904363525371a271527132702130632032a721a787a375a1a3714371a27197317031
private theorem box27686_25_gram1571_checked : box27686_25_gram1571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1569_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1571_run (by decide +kernel)

def box27686_25_gram1569 : Tree 12 := .split 9 0x6021213061203270213032a76072a3717031 1 7 (-32805470775377) box27686_25_gram1570 box27686_25_gram1571
private theorem box27686_25_gram1569_checked : box27686_25_gram1569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1565_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1569_run box27686_25_gram1569_left_eq box27686_25_gram1569_right_eq box27686_25_gram1570_checked box27686_25_gram1571_checked

def box27686_25_gram1565 : Tree 12 := .split 1 0x75a1 3 7 (108234162929868) box27686_25_gram1566 box27686_25_gram1569
private theorem box27686_25_gram1565_checked : box27686_25_gram1565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1564_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1565_run box27686_25_gram1565_left_eq box27686_25_gram1565_right_eq box27686_25_gram1566_checked box27686_25_gram1569_checked

private def box27686_25_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1564_right.bind (run row27686Orientation.signs 13 0x21a7a271405121a750735471a271213032a775a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram1572_run0 : Option (Grid 12) := box27686_25_gram1572_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1572_run0_eq : (box27686_25_gram1564_right.bind (run row27686Orientation.signs 13 0x21a7a271405121a750735471a271213032a775a154a1a471a371)) = box27686_25_gram1572_run0 := by decide +kernel

private theorem box27686_25_gram1572_run : box27686_25_gram1564_right.bind (run row27686Orientation.signs 13 0x21a7a271405121a750735471a271213032a775a154a1a471a371) = box27686_25_gram1572_run0 :=
  box27686_25_gram1572_run0_eq

private def box27686_25_gram1572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1572_run0 0 0 3 7 (108234162929868) false).map Grid.toRows)
private def box27686_25_gram1572_left : Option (Grid 12) := box27686_25_gram1572_leftRows.map Grid.ofRows
private theorem box27686_25_gram1572_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1572_run0 0 0 3 7 (108234162929868) false = box27686_25_gram1572_left := by decide +kernel

private def box27686_25_gram1572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1572_run0 0 0 3 7 (108234162929868) true).map Grid.toRows)
private def box27686_25_gram1572_right : Option (Grid 12) := box27686_25_gram1572_rightRows.map Grid.ofRows
private theorem box27686_25_gram1572_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1572_run0 0 0 3 7 (108234162929868) true = box27686_25_gram1572_right := by decide +kernel

private def box27686_25_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1572_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867176216175762121a761a597537692a27195419231a62198a092a09740213021a780739143615252a1a2713270a940213043a732a787a35273a0739753a072a371537170313270))).map Grid.toRows)
private def box27686_25_gram1573_run0 : Option (Grid 12) := box27686_25_gram1573_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1573_run0_eq : (box27686_25_gram1572_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867176216175762121a761a597537692a27195419231a62198a092a09740213021a780739143615252a1a2713270a940213043a732a787a35273a0739753a072a371537170313270)) = box27686_25_gram1573_run0 := by decide +kernel

private def box27686_25_gram1573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1573_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671762161757621))).map Grid.toRows)
private def box27686_25_gram1573_run32 : Option (Grid 12) := box27686_25_gram1573_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1573_run32_eq : (box27686_25_gram1573_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671762161757621)) = box27686_25_gram1573_run32 := by decide +kernel

private theorem box27686_25_gram1573_run : box27686_25_gram1572_left.bind (run row27686Orientation.signs 40 0x86b996b898b69675867176216175762121a761a597537692a27195419231a62198a092a09740213021a780739143615252a1a2713270a940213043a732a787a35273a0739753a072a371537170313270) = box27686_25_gram1573_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69675867176216175762121a761a597537692a27195419231a62198a092a09740213021a780739143615252a1a2713270a940213043a732a787a35273a0739753a072a371537170313270 box27686_25_gram1573_run0_eq (box27686_25_gram1573_run32_eq)

def box27686_25_gram1573 : Tree 12 := .close 40 0x86b996b898b69675867176216175762121a761a597537692a27195419231a62198a092a09740213021a780739143615252a1a2713270a940213043a732a787a35273a0739753a072a371537170313270
private theorem box27686_25_gram1573_checked : box27686_25_gram1573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1572_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1573_run (by decide +kernel)

private def box27686_25_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1572_right.bind (run row27686Orientation.signs 32 0x819798b6817661a5967587a3a372a6718671a2717621a3212130321086b996b821a79675617587a38673a372635252a1a271527195417621632198a02130321021a780739753914376926372615252a1a271527197419541923192a0a940213043a732a787a3a0739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1574_run0 : Option (Grid 12) := box27686_25_gram1574_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1574_run0_eq : (box27686_25_gram1572_right.bind (run row27686Orientation.signs 32 0x819798b6817661a5967587a3a372a6718671a2717621a3212130321086b996b821a79675617587a38673a372635252a1a271527195417621632198a02130321021a780739753914376926372615252a1a271527197419541923192a0a940213043a732a787a3a0739143a072a3715371437170313270)) = box27686_25_gram1574_run0 := by decide +kernel

private def box27686_25_gram1574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1574_run0.bind (run row27686Orientation.signs 27 0x819798b6817661a5967587a3a372a6718671a2717621a3212130321086b996b821a79675617587a38673a372635252a1a27152719541))).map Grid.toRows)
private def box27686_25_gram1574_run32 : Option (Grid 12) := box27686_25_gram1574_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1574_run32_eq : (box27686_25_gram1574_run0.bind (run row27686Orientation.signs 27 0x819798b6817661a5967587a3a372a6718671a2717621a3212130321086b996b821a79675617587a38673a372635252a1a27152719541)) = box27686_25_gram1574_run32 := by decide +kernel

private theorem box27686_25_gram1574_run : box27686_25_gram1572_right.bind (run row27686Orientation.signs 59 0x819798b6817661a5967587a3a372a6718671a2717621a3212130321086b996b821a79675617587a38673a372635252a1a271527195417621632198a02130321021a780739753914376926372615252a1a271527197419541923192a0a940213043a732a787a3a0739143a072a3715371437170313270) = box27686_25_gram1574_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x819798b6817661a5967587a3a372a6718671a2717621a3212130321086b996b821a79675617587a38673a372635252a1a271527195417621632198a02130321021a780739753914376926372615252a1a271527197419541923192a0a940213043a732a787a3a0739143a072a3715371437170313270 box27686_25_gram1574_run0_eq (box27686_25_gram1574_run32_eq)

def box27686_25_gram1574 : Tree 12 := .close 59 0x819798b6817661a5967587a3a372a6718671a2717621a3212130321086b996b821a79675617587a38673a372635252a1a271527195417621632198a02130321021a780739753914376926372615252a1a271527197419541923192a0a940213043a732a787a3a0739143a072a3715371437170313270
private theorem box27686_25_gram1574_checked : box27686_25_gram1574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1572_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1574_run (by decide +kernel)

def box27686_25_gram1572 : Tree 12 := .split 13 0x21a7a271405121a750735471a271213032a775a154a1a471a371 3 7 (108234162929868) box27686_25_gram1573 box27686_25_gram1574
private theorem box27686_25_gram1572_checked : box27686_25_gram1572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1564_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1572_run box27686_25_gram1572_left_eq box27686_25_gram1572_right_eq box27686_25_gram1573_checked box27686_25_gram1574_checked

def box27686_25_gram1564 : Tree 12 := .split 3 0x3270a2737031 1 10 (106521794291261) box27686_25_gram1565 box27686_25_gram1572
theorem box27686_25_gram1564_checked : box27686_25_gram1564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1550_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1564_run box27686_25_gram1564_left_eq box27686_25_gram1564_right_eq box27686_25_gram1565_checked box27686_25_gram1572_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
