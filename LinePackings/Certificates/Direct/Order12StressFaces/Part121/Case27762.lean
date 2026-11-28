module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Box11

/-! # Ordered-face row 27762

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27762 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27762_0) (.split (206004498580110) (box27762_1) (.split (206373934487043) (box27762_2) (box27762_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27762_4) (box27762_5)) (.split (207851678114774) (box27762_6) (box27762_7))) (.split (208959985835573) (.split (208590549928640) (box27762_8) (box27762_9)) (.split (209329421742506) (box27762_10) (box27762_11))))

theorem tree27762_checked : tree27762.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27762_0_checked (CoherenceTree.withAngles_split_of box27762_1_checked (CoherenceTree.withAngles_split_of box27762_2_checked box27762_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27762_4_checked box27762_5_checked) (CoherenceTree.withAngles_split_of box27762_6_checked box27762_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27762_8_checked box27762_9_checked) (CoherenceTree.withAngles_split_of box27762_10_checked box27762_11_checked))))

def case27762 : FaceCase 12 Order12.bounds tab12 where
  index := 27762
  code := ⟨"12 bcd,adef,agh,aijb,bjHf,bekg,cfIl,clEK,dKG,dLe,fHI,gJh",12,0x214000a10000140204008410410404145,[0x4628405,0xd0ab8806,0x8c03,0x1c613,0x35b4a15,0xafa44e16,0x448c24,0x29023,0x3cd234,0x25633,0x759844,0x6dde54,0x12bb6065,0x1165a675,0x551e84,0x7de484,0x755694,0x9d9c94,0x6468a4,0xac1ab4]⟩
  orientation := row27762Orientation
  cuts := row27762Cuts
  tree := tree27762
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27762_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
