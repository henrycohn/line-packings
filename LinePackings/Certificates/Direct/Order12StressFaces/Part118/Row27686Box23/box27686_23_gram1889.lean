module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1873_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_23_gram1889_run0 : Option (Grid 12) := box27686_23_gram1889_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1889_run0_eq : (box27686_23_gram1873_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_23_gram1889_run0 := by decide +kernel

private theorem box27686_23_gram1889_run : box27686_23_gram1873_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_23_gram1889_run0 :=
  box27686_23_gram1889_run0_eq

private def box27686_23_gram1889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1889_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1889_left : Option (Grid 12) := box27686_23_gram1889_leftRows.map Grid.ofRows
private theorem box27686_23_gram1889_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1889_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1889_left := by decide +kernel

private def box27686_23_gram1889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1889_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1889_right : Option (Grid 12) := box27686_23_gram1889_rightRows.map Grid.ofRows
private theorem box27686_23_gram1889_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1889_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1889_right := by decide +kernel

private def box27686_23_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1889_left.bind (run row27686Orientation.signs 7 0x40315073914375a1437132717031))).map Grid.toRows)
private def box27686_23_gram1890_run0 : Option (Grid 12) := box27686_23_gram1890_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1890_run0_eq : (box27686_23_gram1889_left.bind (run row27686Orientation.signs 7 0x40315073914375a1437132717031)) = box27686_23_gram1890_run0 := by decide +kernel

private theorem box27686_23_gram1890_run : box27686_23_gram1889_left.bind (run row27686Orientation.signs 7 0x40315073914375a1437132717031) = box27686_23_gram1890_run0 :=
  box27686_23_gram1890_run0_eq

private def box27686_23_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1890_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1890_left : Option (Grid 12) := box27686_23_gram1890_leftRows.map Grid.ofRows
private theorem box27686_23_gram1890_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1890_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1890_left := by decide +kernel

private def box27686_23_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1890_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1890_right : Option (Grid 12) := box27686_23_gram1890_rightRows.map Grid.ofRows
private theorem box27686_23_gram1890_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1890_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1890_right := by decide +kernel

private def box27686_23_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1890_left.bind (run row27686Orientation.signs 15 0x87a198408493819398a084a0a94084a787a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram1891_run0 : Option (Grid 12) := box27686_23_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1891_run0_eq : (box27686_23_gram1890_left.bind (run row27686Orientation.signs 15 0x87a198408493819398a084a0a94084a787a380a3a07375a1a471a371a051)) = box27686_23_gram1891_run0 := by decide +kernel

private theorem box27686_23_gram1891_run : box27686_23_gram1890_left.bind (run row27686Orientation.signs 15 0x87a198408493819398a084a0a94084a787a380a3a07375a1a471a371a051) = box27686_23_gram1891_run0 :=
  box27686_23_gram1891_run0_eq

private def box27686_23_gram1891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1891_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1891_left : Option (Grid 12) := box27686_23_gram1891_leftRows.map Grid.ofRows
private theorem box27686_23_gram1891_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1891_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1891_left := by decide +kernel

private def box27686_23_gram1891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1891_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1891_right : Option (Grid 12) := box27686_23_gram1891_rightRows.map Grid.ofRows
private theorem box27686_23_gram1891_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1891_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1891_right := by decide +kernel

private def box27686_23_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1891_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b57182718731b398b198b1849174819397839873917387a1b781973187318490b198917481939783b18382739173807387a184a190319840b3989174b793819397839173807387a19840917484938193978352739173217387a184a032708193978380739143537143717031))).map Grid.toRows)
private def box27686_23_gram1892_run0 : Option (Grid 12) := box27686_23_gram1892_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1892_run0_eq : (box27686_23_gram1891_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b57182718731b398b198b1849174819397839873917387a1b781973187318490b198917481939783b18382739173807387a184a190319840b3989174b793819397839173807387a19840917484938193978352739173217387a184a032708193978380739143537143717031)) = box27686_23_gram1892_run0 := by decide +kernel

private def box27686_23_gram1892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1892_run0.bind (run row27686Orientation.signs 28 0xb265b273b753b562b781b281b57182718731b398b198b1849174819397839873917387a1b781973187318490b198917481939783b1838273))).map Grid.toRows)
private def box27686_23_gram1892_run32 : Option (Grid 12) := box27686_23_gram1892_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1892_run32_eq : (box27686_23_gram1892_run0.bind (run row27686Orientation.signs 28 0xb265b273b753b562b781b281b57182718731b398b198b1849174819397839873917387a1b781973187318490b198917481939783b1838273)) = box27686_23_gram1892_run32 := by decide +kernel

private theorem box27686_23_gram1892_run : box27686_23_gram1891_left.bind (run row27686Orientation.signs 60 0xb265b273b753b562b781b281b57182718731b398b198b1849174819397839873917387a1b781973187318490b198917481939783b18382739173807387a184a190319840b3989174b793819397839173807387a19840917484938193978352739173217387a184a032708193978380739143537143717031) = box27686_23_gram1892_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb265b273b753b562b781b281b57182718731b398b198b1849174819397839873917387a1b781973187318490b198917481939783b18382739173807387a184a190319840b3989174b793819397839173807387a19840917484938193978352739173217387a184a032708193978380739143537143717031 box27686_23_gram1892_run0_eq (box27686_23_gram1892_run32_eq)

def box27686_23_gram1892 : Tree 12 := .close 60 0xb265b273b753b562b781b281b57182718731b398b198b1849174819397839873917387a1b781973187318490b198917481939783b18382739173807387a184a190319840b3989174b793819397839173807387a19840917484938193978352739173217387a184a032708193978380739143537143717031
private theorem box27686_23_gram1892_checked : box27686_23_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1891_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1892_run (by decide +kernel)

private def box27686_23_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1891_right.bind (run row27686Orientation.signs 32 0x52b6b281b57182718731b198b1849174819397838273917387a1b781873184909840b1989174b79381939783b1839173807387a1903184a0b398917481939783807387a198409174849381939783527321738073914387a1403184a0327043a78193a07380739143a3715371437132717031))).map Grid.toRows)
private def box27686_23_gram1893_run0 : Option (Grid 12) := box27686_23_gram1893_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1893_run0_eq : (box27686_23_gram1891_right.bind (run row27686Orientation.signs 32 0x52b6b281b57182718731b198b1849174819397838273917387a1b781873184909840b1989174b79381939783b1839173807387a1903184a0b398917481939783807387a198409174849381939783527321738073914387a1403184a0327043a78193a07380739143a3715371437132717031)) = box27686_23_gram1893_run0 := by decide +kernel

private def box27686_23_gram1893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1893_run0.bind (run row27686Orientation.signs 25 0x52b6b281b57182718731b198b1849174819397838273917387a1b781873184909840b1989174b79381939783b18391738073))).map Grid.toRows)
private def box27686_23_gram1893_run32 : Option (Grid 12) := box27686_23_gram1893_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1893_run32_eq : (box27686_23_gram1893_run0.bind (run row27686Orientation.signs 25 0x52b6b281b57182718731b198b1849174819397838273917387a1b781873184909840b1989174b79381939783b18391738073)) = box27686_23_gram1893_run32 := by decide +kernel

private theorem box27686_23_gram1893_run : box27686_23_gram1891_right.bind (run row27686Orientation.signs 57 0x52b6b281b57182718731b198b1849174819397838273917387a1b781873184909840b1989174b79381939783b1839173807387a1903184a0b398917481939783807387a198409174849381939783527321738073914387a1403184a0327043a78193a07380739143a3715371437132717031) = box27686_23_gram1893_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52b6b281b57182718731b198b1849174819397838273917387a1b781873184909840b1989174b79381939783b1839173807387a1903184a0b398917481939783807387a198409174849381939783527321738073914387a1403184a0327043a78193a07380739143a3715371437132717031 box27686_23_gram1893_run0_eq (box27686_23_gram1893_run32_eq)

def box27686_23_gram1893 : Tree 12 := .close 57 0x52b6b281b57182718731b198b1849174819397838273917387a1b781873184909840b1989174b79381939783b1839173807387a1903184a0b398917481939783807387a198409174849381939783527321738073914387a1403184a0327043a78193a07380739143a3715371437132717031
private theorem box27686_23_gram1893_checked : box27686_23_gram1893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1891_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1893_run (by decide +kernel)

def box27686_23_gram1891 : Tree 12 := .split 15 0x87a198408493819398a084a0a94084a787a380a3a07375a1a471a371a051 3 7 (83941262431810) box27686_23_gram1892 box27686_23_gram1893
private theorem box27686_23_gram1891_checked : box27686_23_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1890_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1891_run box27686_23_gram1891_left_eq box27686_23_gram1891_right_eq box27686_23_gram1892_checked box27686_23_gram1893_checked

private def box27686_23_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1890_right.bind (run row27686Orientation.signs 8 0x984084a780a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1894_run0 : Option (Grid 12) := box27686_23_gram1894_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1894_run0_eq : (box27686_23_gram1890_right.bind (run row27686Orientation.signs 8 0x984084a780a3a07387a175a1a471a371)) = box27686_23_gram1894_run0 := by decide +kernel

private theorem box27686_23_gram1894_run : box27686_23_gram1890_right.bind (run row27686Orientation.signs 8 0x984084a780a3a07387a175a1a471a371) = box27686_23_gram1894_run0 :=
  box27686_23_gram1894_run0_eq

private def box27686_23_gram1894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1894_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1894_left : Option (Grid 12) := box27686_23_gram1894_leftRows.map Grid.ofRows
private theorem box27686_23_gram1894_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1894_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1894_left := by decide +kernel

private def box27686_23_gram1894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1894_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1894_right : Option (Grid 12) := box27686_23_gram1894_rightRows.map Grid.ofRows
private theorem box27686_23_gram1894_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1894_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1894_right := by decide +kernel

private def box27686_23_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1894_left.bind (run row27686Orientation.signs 32 0xb183b398b0839840b39884a0984082738073637287a184a0a94084938193527321738073765398439143904363728471a051503140313270984084a743a787a384938073a371537143717031))).map Grid.toRows)
private def box27686_23_gram1895_run0 : Option (Grid 12) := box27686_23_gram1895_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1895_run0_eq : (box27686_23_gram1894_left.bind (run row27686Orientation.signs 32 0xb183b398b0839840b39884a0984082738073637287a184a0a94084938193527321738073765398439143904363728471a051503140313270984084a743a787a384938073a371537143717031)) = box27686_23_gram1895_run0 := by decide +kernel

private def box27686_23_gram1895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1895_run0.bind (run row27686Orientation.signs 6 0xb183b398b0839840b39884a0))).map Grid.toRows)
private def box27686_23_gram1895_run32 : Option (Grid 12) := box27686_23_gram1895_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1895_run32_eq : (box27686_23_gram1895_run0.bind (run row27686Orientation.signs 6 0xb183b398b0839840b39884a0)) = box27686_23_gram1895_run32 := by decide +kernel

private theorem box27686_23_gram1895_run : box27686_23_gram1894_left.bind (run row27686Orientation.signs 38 0xb183b398b0839840b39884a0984082738073637287a184a0a94084938193527321738073765398439143904363728471a051503140313270984084a743a787a384938073a371537143717031) = box27686_23_gram1895_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb183b398b0839840b39884a0984082738073637287a184a0a94084938193527321738073765398439143904363728471a051503140313270984084a743a787a384938073a371537143717031 box27686_23_gram1895_run0_eq (box27686_23_gram1895_run32_eq)

private def box27686_23_gram1895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1895_run32 0 0 1 7 (-65893543303548) false).map Grid.toRows)
private def box27686_23_gram1895_left : Option (Grid 12) := box27686_23_gram1895_leftRows.map Grid.ofRows
private theorem box27686_23_gram1895_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1895_run32 0 0 1 7 (-65893543303548) false = box27686_23_gram1895_left := by decide +kernel

private def box27686_23_gram1895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1895_run32 0 0 1 7 (-65893543303548) true).map Grid.toRows)
private def box27686_23_gram1895_right : Option (Grid 12) := box27686_23_gram1895_rightRows.map Grid.ofRows
private theorem box27686_23_gram1895_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1895_run32 0 0 1 7 (-65893543303548) true = box27686_23_gram1895_right := by decide +kernel

private def box27686_23_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1895_left.bind (run row27686Orientation.signs 29 0x98b69675984395718621762184a0974043a761a58193978382732173a0738073a65376539143635287a175a1a471a37153714371327187417031))).map Grid.toRows)
private def box27686_23_gram1896_run0 : Option (Grid 12) := box27686_23_gram1896_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1896_run0_eq : (box27686_23_gram1895_left.bind (run row27686Orientation.signs 29 0x98b69675984395718621762184a0974043a761a58193978382732173a0738073a65376539143635287a175a1a471a37153714371327187417031)) = box27686_23_gram1896_run0 := by decide +kernel

private theorem box27686_23_gram1896_run : box27686_23_gram1895_left.bind (run row27686Orientation.signs 29 0x98b69675984395718621762184a0974043a761a58193978382732173a0738073a65376539143635287a175a1a471a37153714371327187417031) = box27686_23_gram1896_run0 :=
  box27686_23_gram1896_run0_eq

def box27686_23_gram1896 : Tree 12 := .close 29 0x98b69675984395718621762184a0974043a761a58193978382732173a0738073a65376539143635287a175a1a471a37153714371327187417031
private theorem box27686_23_gram1896_checked : box27686_23_gram1896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1895_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1896_run (by decide +kernel)

private def box27686_23_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1895_right.bind (run row27686Orientation.signs 32 0xb765b753b562b781b281b57182618741762184a086b9b398b198b19761a5b18496a3849381938273527321738073a653984391438043b792635287a1b781b28153719731403184a092a082a03270a940b7409740b09843a732a7a675b18498a384938193a983a2735273a073807391439043a07275a1a471a37163715371437187417031))).map Grid.toRows)
private def box27686_23_gram1897_run0 : Option (Grid 12) := box27686_23_gram1897_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1897_run0_eq : (box27686_23_gram1895_right.bind (run row27686Orientation.signs 32 0xb765b753b562b781b281b57182618741762184a086b9b398b198b19761a5b18496a3849381938273527321738073a653984391438043b792635287a1b781b28153719731403184a092a082a03270a940b7409740b09843a732a7a675b18498a384938193a983a2735273a073807391439043a07275a1a471a37163715371437187417031)) = box27686_23_gram1897_run0 := by decide +kernel

private def box27686_23_gram1897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1897_run0.bind (run row27686Orientation.signs 32 0xb765b753b562b781b281b57182618741762184a086b9b398b198b19761a5b18496a3849381938273527321738073a653984391438043b792635287a1b781b28153719731))).map Grid.toRows)
private def box27686_23_gram1897_run32 : Option (Grid 12) := box27686_23_gram1897_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1897_run32_eq : (box27686_23_gram1897_run0.bind (run row27686Orientation.signs 32 0xb765b753b562b781b281b57182618741762184a086b9b398b198b19761a5b18496a3849381938273527321738073a653984391438043b792635287a1b781b28153719731)) = box27686_23_gram1897_run32 := by decide +kernel

private def box27686_23_gram1897_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1897_run32.bind (run row27686Orientation.signs 2 0xb765b753))).map Grid.toRows)
private def box27686_23_gram1897_run64 : Option (Grid 12) := box27686_23_gram1897_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1897_run64_eq : (box27686_23_gram1897_run32.bind (run row27686Orientation.signs 2 0xb765b753)) = box27686_23_gram1897_run64 := by decide +kernel

private theorem box27686_23_gram1897_run : box27686_23_gram1895_right.bind (run row27686Orientation.signs 66 0xb765b753b562b781b281b57182618741762184a086b9b398b198b19761a5b18496a3849381938273527321738073a653984391438043b792635287a1b781b28153719731403184a092a082a03270a940b7409740b09843a732a7a675b18498a384938193a983a2735273a073807391439043a07275a1a471a37163715371437187417031) = box27686_23_gram1897_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb765b753b562b781b281b57182618741762184a086b9b398b198b19761a5b18496a3849381938273527321738073a653984391438043b792635287a1b781b28153719731403184a092a082a03270a940b7409740b09843a732a7a675b18498a384938193a983a2735273a073807391439043a07275a1a471a37163715371437187417031 box27686_23_gram1897_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb765b753b562b781b281b57182618741762184a086b9b398b198b19761a5b18496a3849381938273527321738073a653984391438043b792635287a1b781b28153719731 box27686_23_gram1897_run32_eq (box27686_23_gram1897_run64_eq))

def box27686_23_gram1897 : Tree 12 := .close 66 0xb765b753b562b781b281b57182618741762184a086b9b398b198b19761a5b18496a3849381938273527321738073a653984391438043b792635287a1b781b28153719731403184a092a082a03270a940b7409740b09843a732a7a675b18498a384938193a983a2735273a073807391439043a07275a1a471a37163715371437187417031
private theorem box27686_23_gram1897_checked : box27686_23_gram1897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1895_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1897_run (by decide +kernel)

def box27686_23_gram1895 : Tree 12 := .split 38 0xb183b398b0839840b39884a0984082738073637287a184a0a94084938193527321738073765398439143904363728471a051503140313270984084a743a787a384938073a371537143717031 1 7 (-65893543303548) box27686_23_gram1896 box27686_23_gram1897
private theorem box27686_23_gram1895_checked : box27686_23_gram1895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1894_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1895_run box27686_23_gram1895_left_eq box27686_23_gram1895_right_eq box27686_23_gram1896_checked box27686_23_gram1897_checked

private def box27686_23_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1894_right.bind (run row27686Orientation.signs 29 0x63727653b08384a0b39880739843637287a1873184a0819352738073765391436372a051503140313270984084a743a787a38493a37153717031))).map Grid.toRows)
private def box27686_23_gram1898_run0 : Option (Grid 12) := box27686_23_gram1898_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1898_run0_eq : (box27686_23_gram1894_right.bind (run row27686Orientation.signs 29 0x63727653b08384a0b39880739843637287a1873184a0819352738073765391436372a051503140313270984084a743a787a38493a37153717031)) = box27686_23_gram1898_run0 := by decide +kernel

private theorem box27686_23_gram1898_run : box27686_23_gram1894_right.bind (run row27686Orientation.signs 29 0x63727653b08384a0b39880739843637287a1873184a0819352738073765391436372a051503140313270984084a743a787a38493a37153717031) = box27686_23_gram1898_run0 :=
  box27686_23_gram1898_run0_eq

private def box27686_23_gram1898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1898_run0 0 0 1 7 (-65893543303548) false).map Grid.toRows)
private def box27686_23_gram1898_left : Option (Grid 12) := box27686_23_gram1898_leftRows.map Grid.ofRows
private theorem box27686_23_gram1898_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1898_run0 0 0 1 7 (-65893543303548) false = box27686_23_gram1898_left := by decide +kernel

private def box27686_23_gram1898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1898_run0 0 0 1 7 (-65893543303548) true).map Grid.toRows)
private def box27686_23_gram1898_right : Option (Grid 12) := box27686_23_gram1898_rightRows.map Grid.ofRows
private theorem box27686_23_gram1898_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1898_run0 0 0 1 7 (-65893543303548) true = box27686_23_gram1898_right := by decide +kernel

private def box27686_23_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1898_left.bind (run row27686Orientation.signs 32 0x98b6967597839843954387a195715471537187318621762184a082a021a09740213043a761a581939783a273a0738073a653765391439043635287a175a1a471a371537143713271873175317031))).map Grid.toRows)
private def box27686_23_gram1899_run0 : Option (Grid 12) := box27686_23_gram1899_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1899_run0_eq : (box27686_23_gram1898_left.bind (run row27686Orientation.signs 32 0x98b6967597839843954387a195715471537187318621762184a082a021a09740213043a761a581939783a273a0738073a653765391439043635287a175a1a471a371537143713271873175317031)) = box27686_23_gram1899_run0 := by decide +kernel

private def box27686_23_gram1899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1899_run0.bind (run row27686Orientation.signs 7 0x98b6967597839843954387a19571))).map Grid.toRows)
private def box27686_23_gram1899_run32 : Option (Grid 12) := box27686_23_gram1899_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1899_run32_eq : (box27686_23_gram1899_run0.bind (run row27686Orientation.signs 7 0x98b6967597839843954387a19571)) = box27686_23_gram1899_run32 := by decide +kernel

private theorem box27686_23_gram1899_run : box27686_23_gram1898_left.bind (run row27686Orientation.signs 39 0x98b6967597839843954387a195715471537187318621762184a082a021a09740213043a761a581939783a273a0738073a653765391439043635287a175a1a471a371537143713271873175317031) = box27686_23_gram1899_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b6967597839843954387a195715471537187318621762184a082a021a09740213043a761a581939783a273a0738073a653765391439043635287a175a1a471a371537143713271873175317031 box27686_23_gram1899_run0_eq (box27686_23_gram1899_run32_eq)

def box27686_23_gram1899 : Tree 12 := .close 39 0x98b6967597839843954387a195715471537187318621762184a082a021a09740213043a761a581939783a273a0738073a653765391439043635287a175a1a471a371537143713271873175317031
private theorem box27686_23_gram1899_checked : box27686_23_gram1899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1898_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1899_run (by decide +kernel)

private def box27686_23_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1898_right.bind (run row27686Orientation.signs 32 0xb1766175b753b562b781b28187317621b398b19861a5b1848193b183827352732173a65398439143635287a184a03270b740b398b09843a732a7849381938073984391439043a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1900_run0 : Option (Grid 12) := box27686_23_gram1900_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1900_run0_eq : (box27686_23_gram1898_right.bind (run row27686Orientation.signs 32 0xb1766175b753b562b781b28187317621b398b19861a5b1848193b183827352732173a65398439143635287a184a03270b740b398b09843a732a7849381938073984391439043a471a371537143717031)) = box27686_23_gram1900_run0 := by decide +kernel

private def box27686_23_gram1900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1900_run0.bind (run row27686Orientation.signs 8 0xb1766175b753b562b781b28187317621))).map Grid.toRows)
private def box27686_23_gram1900_run32 : Option (Grid 12) := box27686_23_gram1900_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1900_run32_eq : (box27686_23_gram1900_run0.bind (run row27686Orientation.signs 8 0xb1766175b753b562b781b28187317621)) = box27686_23_gram1900_run32 := by decide +kernel

private theorem box27686_23_gram1900_run : box27686_23_gram1898_right.bind (run row27686Orientation.signs 40 0xb1766175b753b562b781b28187317621b398b19861a5b1848193b183827352732173a65398439143635287a184a03270b740b398b09843a732a7849381938073984391439043a471a371537143717031) = box27686_23_gram1900_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb1766175b753b562b781b28187317621b398b19861a5b1848193b183827352732173a65398439143635287a184a03270b740b398b09843a732a7849381938073984391439043a471a371537143717031 box27686_23_gram1900_run0_eq (box27686_23_gram1900_run32_eq)

def box27686_23_gram1900 : Tree 12 := .close 40 0xb1766175b753b562b781b28187317621b398b19861a5b1848193b183827352732173a65398439143635287a184a03270b740b398b09843a732a7849381938073984391439043a471a371537143717031
private theorem box27686_23_gram1900_checked : box27686_23_gram1900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1898_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1900_run (by decide +kernel)

def box27686_23_gram1898 : Tree 12 := .split 29 0x63727653b08384a0b39880739843637287a1873184a0819352738073765391436372a051503140313270984084a743a787a38493a37153717031 1 7 (-65893543303548) box27686_23_gram1899 box27686_23_gram1900
private theorem box27686_23_gram1898_checked : box27686_23_gram1898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1894_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1898_run box27686_23_gram1898_left_eq box27686_23_gram1898_right_eq box27686_23_gram1899_checked box27686_23_gram1900_checked

def box27686_23_gram1894 : Tree 12 := .split 8 0x984084a780a3a07387a175a1a471a371 3 7 (83941262431810) box27686_23_gram1895 box27686_23_gram1898
private theorem box27686_23_gram1894_checked : box27686_23_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1890_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1894_run box27686_23_gram1894_left_eq box27686_23_gram1894_right_eq box27686_23_gram1895_checked box27686_23_gram1898_checked

def box27686_23_gram1890 : Tree 12 := .split 7 0x40315073914375a1437132717031 1 10 (128517674419536) box27686_23_gram1891 box27686_23_gram1894
private theorem box27686_23_gram1890_checked : box27686_23_gram1890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1889_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1890_run box27686_23_gram1890_left_eq box27686_23_gram1890_right_eq box27686_23_gram1891_checked box27686_23_gram1894_checked

private theorem box27686_23_gram1901_run : box27686_23_gram1889_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1889_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1889_right

private def box27686_23_gram1901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1889_right 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1901_left : Option (Grid 12) := box27686_23_gram1901_leftRows.map Grid.ofRows
private theorem box27686_23_gram1901_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1889_right 0 0 1 10 (128517674419536) false = box27686_23_gram1901_left := by decide +kernel

private def box27686_23_gram1901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1889_right 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1901_right : Option (Grid 12) := box27686_23_gram1901_rightRows.map Grid.ofRows
private theorem box27686_23_gram1901_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1889_right 0 0 1 10 (128517674419536) true = box27686_23_gram1901_right := by decide +kernel

private def box27686_23_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1901_left.bind (run row27686Orientation.signs 14 0x9840849380734031984084a743a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1902_run0 : Option (Grid 12) := box27686_23_gram1902_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1902_run0_eq : (box27686_23_gram1901_left.bind (run row27686Orientation.signs 14 0x9840849380734031984084a743a787a380a3a07387a175a1a471a371)) = box27686_23_gram1902_run0 := by decide +kernel

private theorem box27686_23_gram1902_run : box27686_23_gram1901_left.bind (run row27686Orientation.signs 14 0x9840849380734031984084a743a787a380a3a07387a175a1a471a371) = box27686_23_gram1902_run0 :=
  box27686_23_gram1902_run0_eq

private def box27686_23_gram1902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1902_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1902_left : Option (Grid 12) := box27686_23_gram1902_leftRows.map Grid.ofRows
private theorem box27686_23_gram1902_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1902_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1902_left := by decide +kernel

private def box27686_23_gram1902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1902_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1902_right : Option (Grid 12) := box27686_23_gram1902_rightRows.map Grid.ofRows
private theorem box27686_23_gram1902_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1902_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1902_right := by decide +kernel

private def box27686_23_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1902_left.bind (run row27686Orientation.signs 32 0x769296b8862161a5a6536352984063728471978382738073769287a192a0a94081939783a273527321739143904387a19731403184a0327043a784938193a983a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1903_run0 : Option (Grid 12) := box27686_23_gram1903_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1903_run0_eq : (box27686_23_gram1902_left.bind (run row27686Orientation.signs 32 0x769296b8862161a5a6536352984063728471978382738073769287a192a0a94081939783a273527321739143904387a19731403184a0327043a784938193a983a0739143a072a371537143717031)) = box27686_23_gram1903_run0 := by decide +kernel

private def box27686_23_gram1903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1903_run0.bind (run row27686Orientation.signs 7 0x769296b8862161a5a65363529840))).map Grid.toRows)
private def box27686_23_gram1903_run32 : Option (Grid 12) := box27686_23_gram1903_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1903_run32_eq : (box27686_23_gram1903_run0.bind (run row27686Orientation.signs 7 0x769296b8862161a5a65363529840)) = box27686_23_gram1903_run32 := by decide +kernel

private theorem box27686_23_gram1903_run : box27686_23_gram1902_left.bind (run row27686Orientation.signs 39 0x769296b8862161a5a6536352984063728471978382738073769287a192a0a94081939783a273527321739143904387a19731403184a0327043a784938193a983a0739143a072a371537143717031) = box27686_23_gram1903_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x769296b8862161a5a6536352984063728471978382738073769287a192a0a94081939783a273527321739143904387a19731403184a0327043a784938193a983a0739143a072a371537143717031 box27686_23_gram1903_run0_eq (box27686_23_gram1903_run32_eq)

private def box27686_23_gram1903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1903_run32 0 0 1 7 (-54507337646095) false).map Grid.toRows)
private def box27686_23_gram1903_left : Option (Grid 12) := box27686_23_gram1903_leftRows.map Grid.ofRows
private theorem box27686_23_gram1903_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1903_run32 0 0 1 7 (-54507337646095) false = box27686_23_gram1903_left := by decide +kernel

private def box27686_23_gram1903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1903_run32 0 0 1 7 (-54507337646095) true).map Grid.toRows)
private def box27686_23_gram1903_right : Option (Grid 12) := box27686_23_gram1903_rightRows.map Grid.ofRows
private theorem box27686_23_gram1903_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1903_run32 0 0 1 7 (-54507337646095) true = box27686_23_gram1903_right := by decide +kernel

private def box27686_23_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1903_left.bind (run row27686Orientation.signs 28 0x98b6967586759783984387a185a1957185419731762184a061a5849381932173a0738073a653914387a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1904_run0 : Option (Grid 12) := box27686_23_gram1904_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1904_run0_eq : (box27686_23_gram1903_left.bind (run row27686Orientation.signs 28 0x98b6967586759783984387a185a1957185419731762184a061a5849381932173a0738073a653914387a175a1a4715471a371537143717031)) = box27686_23_gram1904_run0 := by decide +kernel

private theorem box27686_23_gram1904_run : box27686_23_gram1903_left.bind (run row27686Orientation.signs 28 0x98b6967586759783984387a185a1957185419731762184a061a5849381932173a0738073a653914387a175a1a4715471a371537143717031) = box27686_23_gram1904_run0 :=
  box27686_23_gram1904_run0_eq

def box27686_23_gram1904 : Tree 12 := .close 28 0x98b6967586759783984387a185a1957185419731762184a061a5849381932173a0738073a653914387a175a1a4715471a371537143717031
private theorem box27686_23_gram1904_checked : box27686_23_gram1904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1903_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1904_run (by decide +kernel)

private def box27686_23_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1903_right.bind (run row27686Orientation.signs 32 0x409898b696758675904387a19571857197314031762184a021a0984096b843a761a58193a273a0738073a653984391439043a072635287a175a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1905_run0 : Option (Grid 12) := box27686_23_gram1905_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1905_run0_eq : (box27686_23_gram1903_right.bind (run row27686Orientation.signs 32 0x409898b696758675904387a19571857197314031762184a021a0984096b843a761a58193a273a0738073a653984391439043a072635287a175a1a4718471a371537143717031)) = box27686_23_gram1905_run0 := by decide +kernel

private def box27686_23_gram1905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1905_run0.bind (run row27686Orientation.signs 3 0x409898b69675))).map Grid.toRows)
private def box27686_23_gram1905_run32 : Option (Grid 12) := box27686_23_gram1905_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1905_run32_eq : (box27686_23_gram1905_run0.bind (run row27686Orientation.signs 3 0x409898b69675)) = box27686_23_gram1905_run32 := by decide +kernel

private theorem box27686_23_gram1905_run : box27686_23_gram1903_right.bind (run row27686Orientation.signs 35 0x409898b696758675904387a19571857197314031762184a021a0984096b843a761a58193a273a0738073a653984391439043a072635287a175a1a4718471a371537143717031) = box27686_23_gram1905_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x409898b696758675904387a19571857197314031762184a021a0984096b843a761a58193a273a0738073a653984391439043a072635287a175a1a4718471a371537143717031 box27686_23_gram1905_run0_eq (box27686_23_gram1905_run32_eq)

def box27686_23_gram1905 : Tree 12 := .close 35 0x409898b696758675904387a19571857197314031762184a021a0984096b843a761a58193a273a0738073a653984391439043a072635287a175a1a4718471a371537143717031
private theorem box27686_23_gram1905_checked : box27686_23_gram1905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1903_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1905_run (by decide +kernel)

def box27686_23_gram1903 : Tree 12 := .split 39 0x769296b8862161a5a6536352984063728471978382738073769287a192a0a94081939783a273527321739143904387a19731403184a0327043a784938193a983a0739143a072a371537143717031 1 7 (-54507337646095) box27686_23_gram1904 box27686_23_gram1905
private theorem box27686_23_gram1903_checked : box27686_23_gram1903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1902_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1903_run box27686_23_gram1903_left_eq box27686_23_gram1903_right_eq box27686_23_gram1904_checked box27686_23_gram1905_checked

private def box27686_23_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1902_right.bind (run row27686Orientation.signs 24 0x6372b18376536372b398984084a0a940819380739143904387a14031327043a784938193a0739143a072a37143717031))).map Grid.toRows)
private def box27686_23_gram1906_run0 : Option (Grid 12) := box27686_23_gram1906_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1906_run0_eq : (box27686_23_gram1902_right.bind (run row27686Orientation.signs 24 0x6372b18376536372b398984084a0a940819380739143904387a14031327043a784938193a0739143a072a37143717031)) = box27686_23_gram1906_run0 := by decide +kernel

private theorem box27686_23_gram1906_run : box27686_23_gram1902_right.bind (run row27686Orientation.signs 24 0x6372b18376536372b398984084a0a940819380739143904387a14031327043a784938193a0739143a072a37143717031) = box27686_23_gram1906_run0 :=
  box27686_23_gram1906_run0_eq

private def box27686_23_gram1906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1906_run0 0 0 1 7 (-54507337646095) false).map Grid.toRows)
private def box27686_23_gram1906_left : Option (Grid 12) := box27686_23_gram1906_leftRows.map Grid.ofRows
private theorem box27686_23_gram1906_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1906_run0 0 0 1 7 (-54507337646095) false = box27686_23_gram1906_left := by decide +kernel

private def box27686_23_gram1906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1906_run0 0 0 1 7 (-54507337646095) true).map Grid.toRows)
private def box27686_23_gram1906_right : Option (Grid 12) := box27686_23_gram1906_rightRows.map Grid.ofRows
private theorem box27686_23_gram1906_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1906_run0 0 0 1 7 (-54507337646095) true = box27686_23_gram1906_right := by decide +kernel

private def box27686_23_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1906_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a596a38673827352732173a653984376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_23_gram1907_run0 : Option (Grid 12) := box27686_23_gram1907_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1907_run0_eq : (box27686_23_gram1906_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a596a38673827352732173a653984376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a37163715371437132717031)) = box27686_23_gram1907_run0 := by decide +kernel

private def box27686_23_gram1907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1907_run0.bind (run row27686Orientation.signs 13 0x21656182826186b996b861a596a38673827352732173a6539843))).map Grid.toRows)
private def box27686_23_gram1907_run32 : Option (Grid 12) := box27686_23_gram1907_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1907_run32_eq : (box27686_23_gram1907_run0.bind (run row27686Orientation.signs 13 0x21656182826186b996b861a596a38673827352732173a6539843)) = box27686_23_gram1907_run32 := by decide +kernel

private theorem box27686_23_gram1907_run : box27686_23_gram1906_left.bind (run row27686Orientation.signs 45 0x21656182826186b996b861a596a38673827352732173a653984376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a37163715371437132717031) = box27686_23_gram1907_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x21656182826186b996b861a596a38673827352732173a653984376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a37163715371437132717031 box27686_23_gram1907_run0_eq (box27686_23_gram1907_run32_eq)

def box27686_23_gram1907 : Tree 12 := .close 45 0x21656182826186b996b861a596a38673827352732173a653984376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a37163715371437132717031
private theorem box27686_23_gram1907_checked : box27686_23_gram1907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1906_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1907_run (by decide +kernel)

private def box27686_23_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1906_right.bind (run row27686Orientation.signs 32 0xb1766175b753b792b562b28197317621b398b198b19761a5b18492a3849381939783b183827352732173a653984391437692635287a1b78184a092a082a03270a940b740b398b09843a732a7b18498a384938193b083a2735273a073807391439043a07287a175a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_23_gram1908_run0 : Option (Grid 12) := box27686_23_gram1908_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1908_run0_eq : (box27686_23_gram1906_right.bind (run row27686Orientation.signs 32 0xb1766175b753b792b562b28197317621b398b198b19761a5b18492a3849381939783b183827352732173a653984391437692635287a1b78184a092a082a03270a940b740b398b09843a732a7b18498a384938193b083a2735273a073807391439043a07287a175a1a471a3715371437197317031)) = box27686_23_gram1908_run0 := by decide +kernel

private def box27686_23_gram1908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1908_run0.bind (run row27686Orientation.signs 26 0xb1766175b753b792b562b28197317621b398b198b19761a5b18492a3849381939783b183827352732173a6539843914376926352))).map Grid.toRows)
private def box27686_23_gram1908_run32 : Option (Grid 12) := box27686_23_gram1908_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1908_run32_eq : (box27686_23_gram1908_run0.bind (run row27686Orientation.signs 26 0xb1766175b753b792b562b28197317621b398b198b19761a5b18492a3849381939783b183827352732173a6539843914376926352)) = box27686_23_gram1908_run32 := by decide +kernel

private theorem box27686_23_gram1908_run : box27686_23_gram1906_right.bind (run row27686Orientation.signs 58 0xb1766175b753b792b562b28197317621b398b198b19761a5b18492a3849381939783b183827352732173a653984391437692635287a1b78184a092a082a03270a940b740b398b09843a732a7b18498a384938193b083a2735273a073807391439043a07287a175a1a471a3715371437197317031) = box27686_23_gram1908_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb1766175b753b792b562b28197317621b398b198b19761a5b18492a3849381939783b183827352732173a653984391437692635287a1b78184a092a082a03270a940b740b398b09843a732a7b18498a384938193b083a2735273a073807391439043a07287a175a1a471a3715371437197317031 box27686_23_gram1908_run0_eq (box27686_23_gram1908_run32_eq)

def box27686_23_gram1908 : Tree 12 := .close 58 0xb1766175b753b792b562b28197317621b398b198b19761a5b18492a3849381939783b183827352732173a653984391437692635287a1b78184a092a082a03270a940b740b398b09843a732a7b18498a384938193b083a2735273a073807391439043a07287a175a1a471a3715371437197317031
private theorem box27686_23_gram1908_checked : box27686_23_gram1908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1906_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1908_run (by decide +kernel)

def box27686_23_gram1906 : Tree 12 := .split 24 0x6372b18376536372b398984084a0a940819380739143904387a14031327043a784938193a0739143a072a37143717031 1 7 (-54507337646095) box27686_23_gram1907 box27686_23_gram1908
private theorem box27686_23_gram1906_checked : box27686_23_gram1906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1902_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1906_run box27686_23_gram1906_left_eq box27686_23_gram1906_right_eq box27686_23_gram1907_checked box27686_23_gram1908_checked

def box27686_23_gram1902 : Tree 12 := .split 14 0x9840849380734031984084a743a787a380a3a07387a175a1a471a371 3 7 (83941262431810) box27686_23_gram1903 box27686_23_gram1906
private theorem box27686_23_gram1902_checked : box27686_23_gram1902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1901_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1902_run box27686_23_gram1902_left_eq box27686_23_gram1902_right_eq box27686_23_gram1903_checked box27686_23_gram1906_checked

private def box27686_23_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1901_right.bind (run row27686Orientation.signs 10 0xa051503150735371403143a787a375a1a471a371))).map Grid.toRows)
private def box27686_23_gram1909_run0 : Option (Grid 12) := box27686_23_gram1909_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1909_run0_eq : (box27686_23_gram1901_right.bind (run row27686Orientation.signs 10 0xa051503150735371403143a787a375a1a471a371)) = box27686_23_gram1909_run0 := by decide +kernel

private theorem box27686_23_gram1909_run : box27686_23_gram1901_right.bind (run row27686Orientation.signs 10 0xa051503150735371403143a787a375a1a471a371) = box27686_23_gram1909_run0 :=
  box27686_23_gram1909_run0_eq

private def box27686_23_gram1909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1909_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1909_left : Option (Grid 12) := box27686_23_gram1909_leftRows.map Grid.ofRows
private theorem box27686_23_gram1909_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1909_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1909_left := by decide +kernel

private def box27686_23_gram1909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1909_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1909_right : Option (Grid 12) := box27686_23_gram1909_rightRows.map Grid.ofRows
private theorem box27686_23_gram1909_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1909_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1909_right := by decide +kernel

private def box27686_23_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1909_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896756175967186217621984061a5a62184a082a761a582738073a6537653635287a19571974084938193a27352732173914390436372403198a03270a94043a732a78073765390436372a072a3715371437197317031))).map Grid.toRows)
private def box27686_23_gram1910_run0 : Option (Grid 12) := box27686_23_gram1910_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1910_run0_eq : (box27686_23_gram1909_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896756175967186217621984061a5a62184a082a761a582738073a6537653635287a19571974084938193a27352732173914390436372403198a03270a94043a732a78073765390436372a072a3715371437197317031)) = box27686_23_gram1910_run0 := by decide +kernel

private def box27686_23_gram1910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1910_run0.bind (run row27686Orientation.signs 17 0x98b696718621762186b996b896756175967186217621984061a5a62184a082a761a5))).map Grid.toRows)
private def box27686_23_gram1910_run32 : Option (Grid 12) := box27686_23_gram1910_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1910_run32_eq : (box27686_23_gram1910_run0.bind (run row27686Orientation.signs 17 0x98b696718621762186b996b896756175967186217621984061a5a62184a082a761a5)) = box27686_23_gram1910_run32 := by decide +kernel

private theorem box27686_23_gram1910_run : box27686_23_gram1909_left.bind (run row27686Orientation.signs 49 0x98b696718621762186b996b896756175967186217621984061a5a62184a082a761a582738073a6537653635287a19571974084938193a27352732173914390436372403198a03270a94043a732a78073765390436372a072a3715371437197317031) = box27686_23_gram1910_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b696718621762186b996b896756175967186217621984061a5a62184a082a761a582738073a6537653635287a19571974084938193a27352732173914390436372403198a03270a94043a732a78073765390436372a072a3715371437197317031 box27686_23_gram1910_run0_eq (box27686_23_gram1910_run32_eq)

def box27686_23_gram1910 : Tree 12 := .close 49 0x98b696718621762186b996b896756175967186217621984061a5a62184a082a761a582738073a6537653635287a19571974084938193a27352732173914390436372403198a03270a94043a732a78073765390436372a072a3715371437197317031
private theorem box27686_23_gram1910_checked : box27686_23_gram1910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1909_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1910_run (by decide +kernel)

private def box27686_23_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1909_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b9967561757621984061a5a653765363529571973184a0213084938193827352738073914363723270984084a743a732a787a3807376536372a072a37153717031))).map Grid.toRows)
private def box27686_23_gram1911_run0 : Option (Grid 12) := box27686_23_gram1911_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1911_run0_eq : (box27686_23_gram1909_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b9967561757621984061a5a653765363529571973184a0213084938193827352738073914363723270984084a743a732a787a3807376536372a072a37153717031)) = box27686_23_gram1911_run0 := by decide +kernel

private def box27686_23_gram1911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1911_run0.bind (run row27686Orientation.signs 6 0x96b898b696718621762186b9))).map Grid.toRows)
private def box27686_23_gram1911_run32 : Option (Grid 12) := box27686_23_gram1911_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1911_run32_eq : (box27686_23_gram1911_run0.bind (run row27686Orientation.signs 6 0x96b898b696718621762186b9)) = box27686_23_gram1911_run32 := by decide +kernel

private theorem box27686_23_gram1911_run : box27686_23_gram1909_right.bind (run row27686Orientation.signs 38 0x96b898b696718621762186b9967561757621984061a5a653765363529571973184a0213084938193827352738073914363723270984084a743a732a787a3807376536372a072a37153717031) = box27686_23_gram1911_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b696718621762186b9967561757621984061a5a653765363529571973184a0213084938193827352738073914363723270984084a743a732a787a3807376536372a072a37153717031 box27686_23_gram1911_run0_eq (box27686_23_gram1911_run32_eq)

def box27686_23_gram1911 : Tree 12 := .close 38 0x96b898b696718621762186b9967561757621984061a5a653765363529571973184a0213084938193827352738073914363723270984084a743a732a787a3807376536372a072a37153717031
private theorem box27686_23_gram1911_checked : box27686_23_gram1911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1909_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1911_run (by decide +kernel)

def box27686_23_gram1909 : Tree 12 := .split 10 0xa051503150735371403143a787a375a1a471a371 3 7 (83941262431810) box27686_23_gram1910 box27686_23_gram1911
private theorem box27686_23_gram1909_checked : box27686_23_gram1909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1901_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1909_run box27686_23_gram1909_left_eq box27686_23_gram1909_right_eq box27686_23_gram1910_checked box27686_23_gram1911_checked

def box27686_23_gram1901 : Tree 12 := .split 0 0x0 1 10 (128517674419536) box27686_23_gram1902 box27686_23_gram1909
private theorem box27686_23_gram1901_checked : box27686_23_gram1901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1889_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1901_run box27686_23_gram1901_left_eq box27686_23_gram1901_right_eq box27686_23_gram1902_checked box27686_23_gram1909_checked

def box27686_23_gram1889 : Tree 12 := .split 3 0x923032707031 1 7 (-60200440474821) box27686_23_gram1890 box27686_23_gram1901
theorem box27686_23_gram1889_checked : box27686_23_gram1889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1873_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1889_run box27686_23_gram1889_left_eq box27686_23_gram1889_right_eq box27686_23_gram1890_checked box27686_23_gram1901_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
