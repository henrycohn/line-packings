module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Box08

/-! # Ordered-face row 26298

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26298 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box26298_0) (.split (206004498580110) (box26298_1) (box26298_2))) (.split (208221114021707) (.split (207482242207841) (box26298_3) (box26298_4)) (.split (208959985835573) (.split (208590549928640) (box26298_5) (box26298_6)) (.split (209329421742506) (box26298_7) (box26298_8))))

theorem tree26298_checked : tree26298.withAngles row26298Pattern row26298Orientation.signs row26298Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26298_0_checked (CoherenceTree.withAngles_split_of box26298_1_checked box26298_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26298_3_checked box26298_4_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26298_5_checked box26298_6_checked) (CoherenceTree.withAngles_split_of box26298_7_checked box26298_8_checked))))

def case26298 : FaceCase 12 Order12.bounds tab12 where
  index := 26298
  code := ⟨"12 bcd,adef,agh,aieb,bdGHf,bej,ckE,cEl,dlK,fLk,gjI,hJi",12,0x250001840000400004008408410444145,[0x1194928407,0xd0b38806,0x8c03,0x1c613,0xd73ab4a17,0xafbc4e16,0x20c23,0x29023,0x1d233,0x25633,0x725844,0x6a1e54,0x86d6065,0x11a31275,0xa95de85,0xeb4d695,0xaced04,0xbca914]⟩
  orientation := row26298Orientation
  cuts := row26298Cuts
  tree := tree26298
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26298_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
