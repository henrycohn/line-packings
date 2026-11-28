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
private def box27686_20_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram923_left.bind (run row27686Orientation.signs 19 0x765363727081807376536372708132708173807376537081807387a170818173807387a175a1))).map Grid.toRows)
private def box27686_20_gram924_run0 : Option (Grid 12) := box27686_20_gram924_run0Rows.map Grid.ofRows
private theorem box27686_20_gram924_run0_eq : (box27686_20_gram923_left.bind (run row27686Orientation.signs 19 0x765363727081807376536372708132708173807376537081807387a170818173807387a175a1)) = box27686_20_gram924_run0 := by decide +kernel

private theorem box27686_20_gram924_run : box27686_20_gram923_left.bind (run row27686Orientation.signs 19 0x765363727081807376536372708132708173807376537081807387a170818173807387a175a1) = box27686_20_gram924_run0 :=
  box27686_20_gram924_run0_eq

private def box27686_20_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram924_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
private def box27686_20_gram924_left : Option (Grid 12) := box27686_20_gram924_leftRows.map Grid.ofRows
private theorem box27686_20_gram924_left_eq : splitChild? row27686Orientation.signs box27686_20_gram924_run0 0 0 3 7 (100747079824984) false = box27686_20_gram924_left := by decide +kernel

private def box27686_20_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram924_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
private def box27686_20_gram924_right : Option (Grid 12) := box27686_20_gram924_rightRows.map Grid.ofRows
private theorem box27686_20_gram924_right_eq : splitChild? row27686Orientation.signs box27686_20_gram924_run0 0 0 3 7 (100747079824984) true = box27686_20_gram924_right := by decide +kernel

private def box27686_20_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram924_left.bind (run row27686Orientation.signs 12 0x9183847381738073637287a1708191803270983080737031))).map Grid.toRows)
private def box27686_20_gram925_run0 : Option (Grid 12) := box27686_20_gram925_run0Rows.map Grid.ofRows
private theorem box27686_20_gram925_run0_eq : (box27686_20_gram924_left.bind (run row27686Orientation.signs 12 0x9183847381738073637287a1708191803270983080737031)) = box27686_20_gram925_run0 := by decide +kernel

private theorem box27686_20_gram925_run : box27686_20_gram924_left.bind (run row27686Orientation.signs 12 0x9183847381738073637287a1708191803270983080737031) = box27686_20_gram925_run0 :=
  box27686_20_gram925_run0_eq

private def box27686_20_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram925_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram925_left : Option (Grid 12) := box27686_20_gram925_leftRows.map Grid.ofRows
private theorem box27686_20_gram925_left_eq : splitChild? row27686Orientation.signs box27686_20_gram925_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram925_left := by decide +kernel

private def box27686_20_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram925_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram925_right : Option (Grid 12) := box27686_20_gram925_rightRows.map Grid.ofRows
private theorem box27686_20_gram925_right_eq : splitChild? row27686Orientation.signs box27686_20_gram925_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram925_right := by decide +kernel

private def box27686_20_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram925_left.bind (run row27686Orientation.signs 15 0x97819871974171949174817497839183817387a184a19871a47197418490))).map Grid.toRows)
private def box27686_20_gram926_run0 : Option (Grid 12) := box27686_20_gram926_run0Rows.map Grid.ofRows
private theorem box27686_20_gram926_run0_eq : (box27686_20_gram925_left.bind (run row27686Orientation.signs 15 0x97819871974171949174817497839183817387a184a19871a47197418490)) = box27686_20_gram926_run0 := by decide +kernel

private theorem box27686_20_gram926_run : box27686_20_gram925_left.bind (run row27686Orientation.signs 15 0x97819871974171949174817497839183817387a184a19871a47197418490) = box27686_20_gram926_run0 :=
  box27686_20_gram926_run0_eq

def box27686_20_gram926 : Tree 12 := .close 15 0x97819871974171949174817497839183817387a184a19871a47197418490
private theorem box27686_20_gram926_checked : box27686_20_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram925_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram926_run (by decide +kernel)

private def box27686_20_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram925_right.bind (run row27686Orientation.signs 32 0x608764a5a6537653637060877653637060877653637060877653637060877653637060877653637060874081849021738073765387a184a140815471537175419831903163703270b3a89183817380737653607287a175a184a1a4715471a3717031))).map Grid.toRows)
private def box27686_20_gram927_run0 : Option (Grid 12) := box27686_20_gram927_run0Rows.map Grid.ofRows
private theorem box27686_20_gram927_run0_eq : (box27686_20_gram925_right.bind (run row27686Orientation.signs 32 0x608764a5a6537653637060877653637060877653637060877653637060877653637060877653637060874081849021738073765387a184a140815471537175419831903163703270b3a89183817380737653607287a175a184a1a4715471a3717031)) = box27686_20_gram927_run0 := by decide +kernel

private def box27686_20_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram927_run0.bind (run row27686Orientation.signs 17 0x608764a5a65376536370608776536370608776536370608776536370608776536370))).map Grid.toRows)
private def box27686_20_gram927_run32 : Option (Grid 12) := box27686_20_gram927_run32Rows.map Grid.ofRows
private theorem box27686_20_gram927_run32_eq : (box27686_20_gram927_run0.bind (run row27686Orientation.signs 17 0x608764a5a65376536370608776536370608776536370608776536370608776536370)) = box27686_20_gram927_run32 := by decide +kernel

private theorem box27686_20_gram927_run : box27686_20_gram925_right.bind (run row27686Orientation.signs 49 0x608764a5a6537653637060877653637060877653637060877653637060877653637060877653637060874081849021738073765387a184a140815471537175419831903163703270b3a89183817380737653607287a175a184a1a4715471a3717031) = box27686_20_gram927_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x608764a5a6537653637060877653637060877653637060877653637060877653637060877653637060874081849021738073765387a184a140815471537175419831903163703270b3a89183817380737653607287a175a184a1a4715471a3717031 box27686_20_gram927_run0_eq (box27686_20_gram927_run32_eq)

private def box27686_20_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram927_run32 0 0 1 10 (35859546445316) false).map Grid.toRows)
private def box27686_20_gram927_left : Option (Grid 12) := box27686_20_gram927_leftRows.map Grid.ofRows
private theorem box27686_20_gram927_left_eq : splitChild? row27686Orientation.signs box27686_20_gram927_run32 0 0 1 10 (35859546445316) false = box27686_20_gram927_left := by decide +kernel

private def box27686_20_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram927_run32 0 0 1 10 (35859546445316) true).map Grid.toRows)
private def box27686_20_gram927_right : Option (Grid 12) := box27686_20_gram927_rightRows.map Grid.ofRows
private theorem box27686_20_gram927_right_eq : splitChild? row27686Orientation.signs box27686_20_gram927_run32 0 0 1 10 (35859546445316) true = box27686_20_gram927_right := by decide +kernel

private def box27686_20_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram927_left.bind (run row27686Orientation.signs 22 0x86b996b898b698409640864096b8608764a58073a653765387a175a184a154a153a1a471a371a45163708640))).map Grid.toRows)
private def box27686_20_gram928_run0 : Option (Grid 12) := box27686_20_gram928_run0Rows.map Grid.ofRows
private theorem box27686_20_gram928_run0_eq : (box27686_20_gram927_left.bind (run row27686Orientation.signs 22 0x86b996b898b698409640864096b8608764a58073a653765387a175a184a154a153a1a471a371a45163708640)) = box27686_20_gram928_run0 := by decide +kernel

private theorem box27686_20_gram928_run : box27686_20_gram927_left.bind (run row27686Orientation.signs 22 0x86b996b898b698409640864096b8608764a58073a653765387a175a184a154a153a1a471a371a45163708640) = box27686_20_gram928_run0 :=
  box27686_20_gram928_run0_eq

def box27686_20_gram928 : Tree 12 := .close 22 0x86b996b898b698409640864096b8608764a58073a653765387a175a184a154a153a1a471a371a45163708640
private theorem box27686_20_gram928_checked : box27686_20_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram927_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram928_run (by decide +kernel)

private def box27686_20_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram927_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2852180864082b6528664a5a6856084a653b25387a185a1849064906370864096b8b58664a5608485738273527381738073a65387a14081857154715371864064a575a184a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram929_run0 : Option (Grid 12) := box27686_20_gram929_run0Rows.map Grid.ofRows
private theorem box27686_20_gram929_run0_eq : (box27686_20_gram927_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2852180864082b6528664a5a6856084a653b25387a185a1849064906370864096b8b58664a5608485738273527381738073a65387a14081857154715371864064a575a184a154a1a471a371)) = box27686_20_gram929_run0 := by decide +kernel

private def box27686_20_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram929_run0.bind (run row27686Orientation.signs 10 0x32103287218782b6b2852180864082b6528664a5))).map Grid.toRows)
private def box27686_20_gram929_run32 : Option (Grid 12) := box27686_20_gram929_run32Rows.map Grid.ofRows
private theorem box27686_20_gram929_run32_eq : (box27686_20_gram929_run0.bind (run row27686Orientation.signs 10 0x32103287218782b6b2852180864082b6528664a5)) = box27686_20_gram929_run32 := by decide +kernel

private theorem box27686_20_gram929_run : box27686_20_gram927_right.bind (run row27686Orientation.signs 42 0x32103287218782b6b2852180864082b6528664a5a6856084a653b25387a185a1849064906370864096b8b58664a5608485738273527381738073a65387a14081857154715371864064a575a184a154a1a471a371) = box27686_20_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x32103287218782b6b2852180864082b6528664a5a6856084a653b25387a185a1849064906370864096b8b58664a5608485738273527381738073a65387a14081857154715371864064a575a184a154a1a471a371 box27686_20_gram929_run0_eq (box27686_20_gram929_run32_eq)

def box27686_20_gram929 : Tree 12 := .close 42 0x32103287218782b6b2852180864082b6528664a5a6856084a653b25387a185a1849064906370864096b8b58664a5608485738273527381738073a65387a14081857154715371864064a575a184a154a1a471a371
private theorem box27686_20_gram929_checked : box27686_20_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram927_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram929_run (by decide +kernel)

def box27686_20_gram927 : Tree 12 := .split 49 0x608764a5a6537653637060877653637060877653637060877653637060877653637060877653637060874081849021738073765387a184a140815471537175419831903163703270b3a89183817380737653607287a175a184a1a4715471a3717031 1 10 (35859546445316) box27686_20_gram928 box27686_20_gram929
private theorem box27686_20_gram927_checked : box27686_20_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram925_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram927_run box27686_20_gram927_left_eq box27686_20_gram927_right_eq box27686_20_gram928_checked box27686_20_gram929_checked

def box27686_20_gram925 : Tree 12 := .split 12 0x9183847381738073637287a1708191803270983080737031 1 7 (-35859546445317) box27686_20_gram926 box27686_20_gram927
private theorem box27686_20_gram925_checked : box27686_20_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram924_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram925_run box27686_20_gram925_left_eq box27686_20_gram925_right_eq box27686_20_gram926_checked box27686_20_gram927_checked

private def box27686_20_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram924_right.bind (run row27686Orientation.signs 28 0x76536370607270814081b193b183847387a1b398817387a19831918381737653637287a132709830b7839173817380737653637270313270))).map Grid.toRows)
private def box27686_20_gram930_run0 : Option (Grid 12) := box27686_20_gram930_run0Rows.map Grid.ofRows
private theorem box27686_20_gram930_run0_eq : (box27686_20_gram924_right.bind (run row27686Orientation.signs 28 0x76536370607270814081b193b183847387a1b398817387a19831918381737653637287a132709830b7839173817380737653637270313270)) = box27686_20_gram930_run0 := by decide +kernel

private theorem box27686_20_gram930_run : box27686_20_gram924_right.bind (run row27686Orientation.signs 28 0x76536370607270814081b193b183847387a1b398817387a19831918381737653637287a132709830b7839173817380737653637270313270) = box27686_20_gram930_run0 :=
  box27686_20_gram930_run0_eq

private def box27686_20_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram930_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram930_left : Option (Grid 12) := box27686_20_gram930_leftRows.map Grid.ofRows
private theorem box27686_20_gram930_left_eq : splitChild? row27686Orientation.signs box27686_20_gram930_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram930_left := by decide +kernel

private def box27686_20_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram930_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram930_right : Option (Grid 12) := box27686_20_gram930_rightRows.map Grid.ofRows
private theorem box27686_20_gram930_right_eq : splitChild? row27686Orientation.signs box27686_20_gram930_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram930_right := by decide +kernel

private def box27686_20_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram930_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_20_gram931_run0 : Option (Grid 12) := box27686_20_gram931_run0Rows.map Grid.ofRows
private theorem box27686_20_gram931_run0_eq : (box27686_20_gram930_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_20_gram931_run0 := by decide +kernel

private theorem box27686_20_gram931_run : box27686_20_gram930_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_20_gram931_run0 :=
  box27686_20_gram931_run0_eq

def box27686_20_gram931 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_20_gram931_checked : box27686_20_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram930_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram931_run (by decide +kernel)

private def box27686_20_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram930_right.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81a2719831b1a9608721737653ba817081ba71a9715371754163703270b1976087a98397839183817380737653607287a175a1b7817081a371973170316370))).map Grid.toRows)
private def box27686_20_gram932_run0 : Option (Grid 12) := box27686_20_gram932_run0Rows.map Grid.ofRows
private theorem box27686_20_gram932_run0_eq : (box27686_20_gram930_right.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81a2719831b1a9608721737653ba817081ba71a9715371754163703270b1976087a98397839183817380737653607287a175a1b7817081a371973170316370)) = box27686_20_gram932_run0 := by decide +kernel

private def box27686_20_gram932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram932_run0.bind (run row27686Orientation.signs 4 0x80b990b8b062b2a1))).map Grid.toRows)
private def box27686_20_gram932_run32 : Option (Grid 12) := box27686_20_gram932_run32Rows.map Grid.ofRows
private theorem box27686_20_gram932_run32_eq : (box27686_20_gram932_run0.bind (run row27686Orientation.signs 4 0x80b990b8b062b2a1)) = box27686_20_gram932_run32 := by decide +kernel

private theorem box27686_20_gram932_run : box27686_20_gram930_right.bind (run row27686Orientation.signs 36 0x80b990b8b062b2a1ba81a2719831b1a9608721737653ba817081ba71a9715371754163703270b1976087a98397839183817380737653607287a175a1b7817081a371973170316370) = box27686_20_gram932_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x80b990b8b062b2a1ba81a2719831b1a9608721737653ba817081ba71a9715371754163703270b1976087a98397839183817380737653607287a175a1b7817081a371973170316370 box27686_20_gram932_run0_eq (box27686_20_gram932_run32_eq)

def box27686_20_gram932 : Tree 12 := .close 36 0x80b990b8b062b2a1ba81a2719831b1a9608721737653ba817081ba71a9715371754163703270b1976087a98397839183817380737653607287a175a1b7817081a371973170316370
private theorem box27686_20_gram932_checked : box27686_20_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram930_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram932_run (by decide +kernel)

def box27686_20_gram930 : Tree 12 := .split 28 0x76536370607270814081b193b183847387a1b398817387a19831918381737653637287a132709830b7839173817380737653637270313270 1 7 (-35859546445317) box27686_20_gram931 box27686_20_gram932
private theorem box27686_20_gram930_checked : box27686_20_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram924_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram930_run box27686_20_gram930_left_eq box27686_20_gram930_right_eq box27686_20_gram931_checked box27686_20_gram932_checked

def box27686_20_gram924 : Tree 12 := .split 19 0x765363727081807376536372708132708173807376537081807387a170818173807387a175a1 3 7 (100747079824984) box27686_20_gram925 box27686_20_gram930
theorem box27686_20_gram924_checked : box27686_20_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram923_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram924_run box27686_20_gram924_left_eq box27686_20_gram924_right_eq box27686_20_gram925_checked box27686_20_gram930_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
