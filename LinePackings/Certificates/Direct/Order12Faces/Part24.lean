module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case27009 : FaceCase 12 Order12.bounds tab12 where
  index := 27009
  code := ⟨"12 bcd,adef,agh,aieb,bdijk,blg,cfKh,cgji,dhje,eihL,eLG,fJK",12,0xa01000084014100414040410400444145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x20c23,0x55a6f6d1028,0x1d233,0x4d58e95d638,0x39843,0x35e53,0x22063,0x45273,0x4a083,0xa5e484,0x46693,0x9daa94,0x656ca4,0xbd1ab4,0x424e3,0x4e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 3⟩,
    .sector ⟨8, [6, 16, 18, 20, 2], 3⟩,
    .sector ⟨8, [18, 20, 2, 6, 16], 1⟩,
    .sector ⟨10, [2, 22, 12], 2⟩,
    .sector ⟨12, [4, 10, 21, 14], 2⟩,
    .sector ⟨14, [4, 12, 18, 16], 2⟩,
    .sector ⟨14, [12, 18, 16, 4], 1⟩,
    .sector ⟨14, [12, 18, 16, 4], 2⟩,
    .fan ⟨8,2,6,16⟩,
    .fan ⟨8,6,16,18⟩]
  tree := .box (.close 3 0x93a2a9629681)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case27855 : FaceCase 12 Order12.bounds tab12 where
  index := 27855
  code := ⟨"12 bcd,adef,agh,aijb,bjk,blg,cflKh,cgKi,dhK,dLe,eLGHI,fJKg",12,0xa05000a84000140404040410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0x55a678d1028,0x3cd234,0x4d60695d638,0x39843,0x35e53,0xa5e484,0x9daa94,0x32ca3,0x5dab3,0x3aac3,0x56cc3,0x51ed3,0x5e8d3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20], 2⟩,
    .sector ⟨20, [23, 13, 15, 17, 8], 3⟩,
    .fan ⟨20,13,15,17⟩,
    .fan ⟨22,21,12,10⟩]
  tree := .box (.close 4 0x51a885b6b8a68531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case27890 : FaceCase 12 Order12.bounds tab12 where
  index := 27890
  code := ⟨"12 bcd,adef,agh,aijb,bkG,bGH,clKEF,cFi,dhLj,diLk,ejLG,gIJK",12,0xa84001084010040404020428400404145,[0x232d17a8408,0x6838805,0x8c03,0x1c613,0x1add0bb4a18,0x57c4e15,0x8a48c25,0x535024,0x79d5235,0x4b1634,0x72d844,0x6a9e54,0x4a063,0x46673,0x36883,0x55893,0x56cc3,0x5e8d3,0x4af03,0x5a713,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨12, [4, 22, 21, 9, 11], 1⟩,
    .sector ⟨12, [4, 22, 21, 9, 11], 2⟩,
    .sector ⟨12, [4, 22, 21, 9, 11], 4⟩,
    .sector ⟨12, [22, 21, 9, 11, 4], 3⟩,
    .sector ⟨12, [21, 9, 11, 4, 22], 2⟩,
    .sector ⟨14, [4, 11, 16], 2⟩,
    .sector ⟨14, [11, 16, 4], 1⟩,
    .sector ⟨16, [6, 14, 23, 18], 2⟩,
    .fan ⟨22,17,19,21⟩]
  tree := .box (.close 3 0xb2a882a585b3)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case28062 : FaceCase 12 Order12.bounds tab12 where
  index := 28062
  code := ⟨"12 bcd,adef,agh,aijeb,bdHf,beHk,ckIJl,clEF,dKGj,diGL,fIg,gJh",12,0x214000850012040204028400410444145,[0x8ca28406,0x1a155b8807,0x8c03,0x1c613,0x6bab4a16,0x15eaa44e17,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x6dde54,0x4a063,0x87de465,0x13b39275,0x46673,0x29e83,0x39693,0x4e2c3,0x5a6c3,0x468c3,0x560d3,0x424d3,0x4aed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 1⟩,
    .sector ⟨10, [8, 15, 20, 2], 2⟩,
    .sector ⟨12, [4, 20, 17, 19, 22], 1⟩,
    .sector ⟨12, [4, 20, 17, 19, 22], 2⟩,
    .sector ⟨12, [4, 20, 17, 19, 22], 3⟩,
    .sector ⟨14, [4, 22, 9, 11], 2⟩,
    .sector ⟨14, [4, 22, 9, 11], 3⟩,
    .sector ⟨16, [6, 21, 13, 18], 1⟩,
    .sector ⟨16, [6, 21, 13, 18], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 6 0xa2646483a253849264929240)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case28363 : FaceCase 12 Order12.bounds tab12 where
  index := 28363
  code := ⟨"12 bcd,adef,agh,aijeb,bdjf,bekg,cfI,cIlK,dGHL,dLe,fLH,hIJK",12,0xa90000210000140a04000410410444145,[0x4628405,0x341abab8808,0x8c03,0x1c613,0x35b4a15,0x2be8a644e18,0x20c23,0x29023,0x1d233,0x25633,0x745844,0x6c1e54,0x95e064,0x22463,0x4d273,0x8da674,0xaa5e485,0x13b55695,0x5a2e3,0x56ce3,0x5e8f3,0x42ef3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨8, [18, 10, 2, 6], 1⟩,
    .sector ⟨16, [6, 13, 15, 23], 2⟩,
    .sector ⟨20, [10, 23, 15], 2⟩,
    .sector ⟨22, [14, 17, 19, 21], 2⟩,
    .fan ⟨8,2,6,18⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 2 0x97539531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case28581 : FaceCase 12 Order12.bounds tab12 where
  index := 28581
  code := ⟨"12 bcd,adef,agh,aijeb,bdkf,beg,cfJlh,cgli,dhl,dGk,ejL,gKih",12,0x854001004002040404040410410444145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x20c23,0x29023,0x1d233,0x25633,0x39843,0x35e53,0x93569ada068,0x452464,0x9d5274,0x8de88532678,0xb566c4,0x3acc3,0x5ded3,0x952ed4,0x42ce3,0x5e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 1⟩,
    .sector ⟨12, [10, 19, 22, 14, 4], 1⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 1 0x9540)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case28669 : FaceCase 12 Order12.bounds tab12 where
  index := 28669
  code := ⟨"12 bcd,adef,agh,aijkb,bkGf,beGH,clEF,cFi,dhLj,diLk,dje,gIJ",12,0x284001005010040404020428410404145,[0x232d17a8408,0x6838805,0x8c03,0x1c613,0x1add0bb4a18,0x57c4e15,0x450c24,0x29023,0x3d5234,0x25633,0x72d844,0x6a9e54,0x4a063,0x52463,0x46673,0x4ea73,0x29a83,0xdbca885,0x31693,0x159d9895,0x4af03,0x5a713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 3⟩,
    .sector ⟨6, [16, 18, 20, 2, 0], 3⟩,
    .sector ⟨6, [18, 20, 2, 0, 16], 2⟩,
    .sector ⟨14, [11, 16, 4], 1⟩,
    .sector ⟨22, [12, 17, 19], 1⟩,
    .sector ⟨22, [12, 17, 19], 2⟩,
    .fan ⟨10,2,8,13⟩]
  tree := .box (.close 7 0x96819651865196419541953194a0)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case28748 : FaceCase 12 Order12.bounds tab12 where
  index := 28748
  code := ⟨"12 bcd,adef,agh,aijkb,bklf,belg,cfI,cIJL,dGHj,diHk,dje,eHf",12,0x21401005018040a04000410410404145,[0x4628405,0x341abbb8808,0x8c03,0x1c613,0x35b4a15,0x2beca644e18,0x450c24,0x29023,0x3d5234,0x25633,0x745844,0x6c1e54,0x4a063,0x52463,0x46673,0x4ea73,0x167ca885,0x2ac83,0x5d693,0x159bae95,0x4e2e3,0x424f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 3⟩,
    .sector ⟨6, [16, 18, 20, 2, 0], 3⟩,
    .sector ⟨6, [18, 20, 2, 0, 16], 2⟩,
    .sector ⟨8, [2, 20, 22, 10], 2⟩,
    .sector ⟨14, [17, 19, 23, 4], 2⟩,
    .sector ⟨14, [19, 23, 4, 17], 1⟩]
  tree := .box (.close 5 0xb981b9519541953194a0)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case28910 : FaceCase 12 Order12.bounds tab12 where
  index := 28910
  code := ⟨"12 bcd,adef,aghi,aijeb,bdHkf,bekg,cfk,cJE,cld,dlH,eLgf,iKj",12,0x940000054008040005008410410444145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x20c23,0x29023,0x1d233,0x25633,0x1d3bd1846,0x216aa5c46,0x1b5b49e56,0x1e8a5e256,0x95a064,0x43e464,0x9b9274,0x8de674,0x2a883,0x55693,0x328a3,0x55ab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨4, [14, 16, 0, 12], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 1⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 2⟩,
    .sector ⟨8, [2, 6, 15, 20, 10], 2⟩,
    .sector ⟨12, [4, 10, 20], 2⟩,
    .sector ⟨14, [4, 19, 9], 2⟩,
    .sector ⟨22, [16, 21, 18], 1⟩,
    .sector ⟨22, [21, 18, 16], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,20,10,2⟩]
  tree := .box (.close 6 0xa84242a1a8919871a9418740)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29119 : FaceCase 12 Order12.bounds tab12 where
  index := 29119
  code := ⟨"12 bcd,adef,aghi,aijeb,bdjf,bekg,cfkh,cgkJ,cld,dlHe,fLhg,iKj",12,0x940000150008140005040410410444145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x20c23,0x29023,0x1d233,0x25633,0x39843,0x85aab4cdc48,0x35e53,0x7c90aa5e258,0x95a064,0x22463,0x4d273,0x8de674,0x328a3,0x55ab3,0x3a8c3,0x55ed3,0x9de8e4,0xada4f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨8, [18, 10, 2, 6], 1⟩,
    .sector ⟨18, [6, 22, 15, 8], 2⟩,
    .fan ⟨2,6,8,10⟩,
    .fan ⟨6,18,8,2⟩,
    .fan ⟨20,14,12,10⟩]
  tree := .box (.close 3 0x705350919531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29195 : FaceCase 12 Order12.bounds tab12 where
  index := 29195
  code := ⟨"12 bcd,adef,aghi,aijeb,bdjkf,bekg,cfk,cJl,cld,dHe,eLgf,hKi",12,0x850000054008140005000410410444145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x20c23,0x29023,0x1d233,0x25633,0x74cf1bd1848,0x859c44,0x6d6d0349e58,0x7de254,0x22463,0x4d273,0x14bbe485,0x2a883,0x55693,0x1375aa95,0x328a3,0x55ab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14, 16], 1⟩,
    .sector ⟨4, [12, 14, 16, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨8, [18, 20, 10, 2, 6], 2⟩,
    .sector ⟨10, [2, 8, 20, 12], 3⟩,
    .fan ⟨2,6,8,10⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,18⟩,
    .fan ⟨20,12,10,8⟩]
  tree := .box (.close 7 0x8654859364818641954185318640)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29242 : FaceCase 12 Order12.bounds tab12 where
  index := 29242
  code := ⟨"12 bcd,adef,aghi,aijeb,bdkf,beg,cfJh,cgKi,chld,dlG,eHL,iKj",12,0x940000204002040405040410410444145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x20c23,0x29023,0x1d233,0x25633,0x39843,0x41c43,0x35e53,0x3e253,0x95a064,0x1147b6466,0x26c755276,0x8de674,0x14c9de886,0x2b6935696,0x85aae4,0xa5e2f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 1⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 2⟩,
    .sector ⟨8, [2, 6, 20, 10], 2⟩,
    .sector ⟨12, [4, 10, 19, 14], 2⟩,
    .sector ⟨14, [4, 12, 21, 16], 2⟩,
    .sector ⟨22, [21, 18, 16], 1⟩,
    .fan ⟨2,0,6,8⟩]
  tree := .box (.close 5 0xa092a072a091a941a041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
